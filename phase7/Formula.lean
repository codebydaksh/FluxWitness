import ErrorCore

/-! A verified rounding calculator.

A formula is a tree of `+`, `-`, `*`, `/` on numbered inputs. `analyze` computes, with exact
fractions, how large the result can be and how large its rounding error can be. `analyze_sound`
proves once and for all that the computed numbers are right for the binary64 program.

Sizes are in units of `M ^ deg` (`deg` may be negative), where `M` bounds the cell values. So one computation covers every
`M` between `2⁻¹⁰⁰` and `2¹⁰⁰`. Errors are in units of `2⁻⁵³ M ^ deg`. -/

set_option autoImplicit false
set_option exponentiation.threshold 3000

namespace FluxWitnessP7
open FluxWitnessP3 (Rd add_ok sub_ok mul_ok div_ok)
open FluxWitnessP2 (dec Fin64)

inductive Formula where
  | var (i : Nat)
  /-- a literal in the program, with its exact value -/
  | lit (x : Float) (r : ℚ)
  | add (a b : Formula)
  | sub (a b : Formula)
  | mul (a b : Formula)
  /-- division by input number `i` -/
  | div (a : Formula) (i : Nat)

/-- What is known about an input: `|value| ≤ size * M ^ deg`, and `low ≤ |value|` (used for division). -/
structure Range where
  size : ℚ
  deg : Int
  low : ℚ := 0

/-- Result of the analysis. -/
structure Bound where
  size : ℚ
  err : ℚ
  deg : Int

namespace Formula

/-- The program: every operation in binary64. -/
def float (x : Nat → Float) : Formula → Float
  | var i => x i
  | lit c _ => c
  | add a b => a.float x + b.float x
  | sub a b => a.float x - b.float x
  | mul a b => a.float x * b.float x
  | div a i => a.float x / x i

/-- The same formula in exact arithmetic. -/
noncomputable def exact (v : Nat → ℝ) : Formula → ℝ
  | var i => v i
  | lit _ r => r
  | add a b => a.exact v + b.exact v
  | sub a b => a.exact v - b.exact v
  | mul a b => a.exact v * b.exact v
  | div a i => a.exact v / v i

/-- The literals are finite and have the stated values. -/
def Literals : Formula → Prop
  | var _ => True
  | lit c r => Fin64 c ∧ dec c = r
  | add a b | sub a b | mul a b => a.Literals ∧ b.Literals
  | div a _ => a.Literals

end Formula

/-- Bound after one more rounding. `s` bounds the exact value, `e` the error before the rounding. -/
def rounded (s e : ℚ) (d : Int) : Option Bound :=
  if -2 ≤ d ∧ d ≤ 2 ∧ 0 ≤ s ∧ 0 ≤ e ∧ s + e ≤ 2^500 then some ⟨s, e + (s + e/2^53) + 1/2^200, d⟩ else none

/-- **The calculator.** -/
def analyze (rs : List Range) : Formula → Option Bound
  | .var i => rs[i]?.bind fun r => if 0 ≤ r.size then some ⟨r.size, 0, r.deg⟩ else none
  | .lit _ r => some ⟨|r|, 0, 0⟩
  | .add a b | .sub a b =>
    (analyze rs a).bind fun p => (analyze rs b).bind fun q =>
      if p.deg = q.deg then rounded (p.size + q.size) (p.err + q.err) p.deg else none
  | .mul a b =>
    (analyze rs a).bind fun p => (analyze rs b).bind fun q =>
      rounded (p.size * q.size) (p.size * q.err + p.err * q.size + p.err * q.err / 2^53)
        (p.deg + q.deg)
  | .div a i =>
    (analyze rs a).bind fun p => rs[i]?.bind fun r =>
      if 0 < r.low then rounded (p.size / r.low) (p.err / r.low) p.deg else none

/-- The computed rounding constant, rounded up to a whole number. -/
def constant (rs : List Range) (f : Formula) : Option Nat :=
  (analyze rs f).map fun b => ⌈b.err⌉₊

/-- What `analyze` promises about a float `x` and an exact value `r`. -/
def Holds (b : Bound) (M : ℝ) (x : Float) (r : ℝ) : Prop :=
  0 ≤ b.size ∧ 0 ≤ b.err ∧ Fin64 x ∧ |r| ≤ b.size * M^b.deg ∧
    |dec x - r| ≤ b.err * (1/2^53 * M^b.deg)

/-- What must be true of an input. -/
def Within (r : Range) (M : ℝ) (x : Float) : Prop :=
  Fin64 x ∧ |dec x| ≤ r.size * M^r.deg ∧ (r.low : ℝ) ≤ |dec x|

/-- One rounding, in the units of the calculator. -/
theorem rounded_sound {s e : ℚ} {d : Int} {b : Bound} {M x r : ℝ} (hM0 : 1/2^100 ≤ M)
    (hM1 : M ≤ 2^100) (h : rounded s e d = some b) (hr : |r| ≤ s * M^d)
    (hx : |x - r| ≤ e * (1/2^53 * M^d)) :
    |x| ≤ 2^900 ∧ ∀ z : Float, Fin64 z → dec z = Rd x → Holds b M z r := by
  unfold rounded at h
  split_ifs at h with c
  obtain ⟨hd', hd, s0, e0, lim⟩ := c
  cases h
  have s0' : (0:ℝ) ≤ s := by exact_mod_cast s0
  have e0' : (0:ℝ) ≤ e := by exact_mod_cast e0
  have lim' : (s:ℝ) + e ≤ 2^500 := by exact_mod_cast lim
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM0
  obtain ⟨m, hm⟩ : ∃ m, m = M^d := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have inv0 : 1/2^100 ≤ M⁻¹ := by
    rw [one_div]
    exact inv_anti₀ M0 hM1
  have inv1 : M⁻¹ ≤ 2^100 := by
    rw [inv_le_comm₀ M0 (by positivity), ← one_div]
    exact hM0
  have sq (y : ℝ) (y0 : 1/2^100 ≤ y) (y1 : y ≤ 2^100) :
      (1:ℝ)/2^200 ≤ y^2 ∧ y^2 ≤ 2^200 := by
    have a : (0:ℝ) ≤ 1/2^100 := by positivity
    have h1 := pow_le_pow_left₀ a y0 2
    have h2 := pow_le_pow_left₀ (a.trans y0) y1 2
    have h3 : ((1:ℝ)/2^100)^2 = 1/2^200 := by norm_num
    have h4 : ((2:ℝ)^100)^2 = 2^200 := by norm_num
    constructor <;> linarith
  have one0 : (1:ℝ)/2^200 ≤ 1/2^100 := by norm_num
  have one1 : (2:ℝ)^100 ≤ 2^200 := by norm_num
  have range : (1:ℝ)/2^200 ≤ m ∧ m ≤ 2^200 := by
    rw [hm]
    have cases : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases cases with h | h | h | h | h <;> subst h
    · have e : M^(-2 : ℤ) = (M⁻¹)^2 := by
        rw [zpow_neg, inv_pow]
        rfl
      rw [e]
      exact sq _ inv0 inv1
    · rw [zpow_neg_one]
      constructor <;> linarith
    · rw [zpow_zero]
      constructor <;> norm_num
    · rw [zpow_one]
      constructor <;> linarith
    · exact sq M hM0 hM1
  obtain ⟨low, high⟩ := range
  rw [← hm] at hr hx
  have size : |x| ≤ (s + e/2^53) * m := by
    have := abs_add_le (x - r) r
    rw [sub_add_cancel] at this
    nlinarith
  have small : (e:ℝ)/2^53 ≤ e := div_le_self e0' (by norm_num)
  constructor
  · calc |x| ≤ (s + e/2^53) * m := size
      _ ≤ 2^500 * 2^200 := mul_le_mul (by linarith) high m0.le (by positivity)
      _ ≤ 2^900 := by norm_num
  intro z fz dz
  refine ⟨s0, by positivity, fz, by rw [← hm]; exact hr, ?_⟩
  have r1 := FluxWitnessP6.round_le x _ size
  have tiny : (1:ℝ)/2^500 ≤ 1/2^200 * (1/2^53 * m) := by
    have h1 : (1:ℝ)/2^500 ≤ 1/2^200 * (1/2^53 * (1/2^200)) := by norm_num
    have h2 : (1:ℝ)/2^200 * (1/2^53 * (1/2^200)) ≤ 1/2^200 * (1/2^53 * m) := by gcongr
    linarith
  have t := abs_add_le (Rd x - x) (x - r)
  rw [sub_add_sub_cancel] at t
  rw [dz, ← hm]
  push_cast
  have e1 : ((e:ℝ) + (s + e/2^53) + 1/2^200) * (1/2^53 * m) =
      e * (1/2^53 * m) + 1/2^53 * ((s + e/2^53) * m) + 1/2^200 * (1/2^53 * m) := by ring
  rw [e1]
  linarith

/-- **The calculator is right.** -/
theorem analyze_sound (rs : List Range) (x : Nat → Float) (M : ℝ) (hM0 : 1/2^100 ≤ M)
    (hM1 : M ≤ 2^100) (hx : ∀ i r, rs[i]? = some r → Within r M (x i)) (f : Formula)
    (hl : f.Literals) (b : Bound) (h : analyze rs f = some b) :
    Holds b M (f.float x) (f.exact fun i => dec (x i)) := by
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM0
  induction f generalizing b with
  | var i =>
    simp only [analyze, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split_ifs at h with c
    cases h
    obtain ⟨h1, h2, -⟩ := hx i r hr
    exact ⟨c, le_rfl, h1, h2, by simp [Formula.float, Formula.exact]⟩
  | lit c r =>
    simp only [analyze, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := hl
    exact ⟨abs_nonneg _, le_rfl, h1, by simp [Formula.exact], by simp [Formula.float, Formula.exact, h2]⟩
  | add p q ihp ihq =>
    simp only [analyze, Option.bind_eq_some_iff] at h
    obtain ⟨bp, hp, bq, hq, h⟩ := h
    split_ifs at h with c
    obtain ⟨p0, p1, pf, ps, pe⟩ := ihp hl.1 bp hp
    obtain ⟨q0, q1, qf, qs, qe⟩ := ihq hl.2 bq hq
    rw [← c] at qs qe
    obtain ⟨cap, fin⟩ := rounded_sound hM0 hM1 h
      (r := p.exact (fun i => dec (x i)) + q.exact (fun i => dec (x i)))
      (x := dec (p.float x) + dec (q.float x))
      ((abs_add_le _ _).trans (by push_cast; linarith))
      (by
        rw [add_sub_add_comm]
        exact (abs_add_le _ _).trans (by push_cast; linarith))
    obtain ⟨f1, d1⟩ := add_ok _ _ pf qf cap
    exact fin _ f1 d1
  | sub p q ihp ihq =>
    simp only [analyze, Option.bind_eq_some_iff] at h
    obtain ⟨bp, hp, bq, hq, h⟩ := h
    split_ifs at h with c
    obtain ⟨p0, p1, pf, ps, pe⟩ := ihp hl.1 bp hp
    obtain ⟨q0, q1, qf, qs, qe⟩ := ihq hl.2 bq hq
    rw [← c] at qs qe
    obtain ⟨cap, fin⟩ := rounded_sound hM0 hM1 h
      (r := p.exact (fun i => dec (x i)) - q.exact (fun i => dec (x i)))
      (x := dec (p.float x) - dec (q.float x))
      ((abs_sub _ _).trans (by push_cast; linarith))
      (by
        rw [sub_sub_sub_comm]
        exact (abs_sub _ _).trans (by push_cast; linarith))
    obtain ⟨f1, d1⟩ := sub_ok _ _ pf qf cap
    exact fin _ f1 d1
  | mul p q ihp ihq =>
    simp only [analyze, Option.bind_eq_some_iff] at h
    obtain ⟨bp, hp, bq, hq, h⟩ := h
    obtain ⟨p0, p1, pf, ps, pe⟩ := ihp hl.1 bp hp
    obtain ⟨q0, q1, qf, qs, qe⟩ := ihq hl.2 bq hq
    have p0' : (0:ℝ) ≤ bp.size := by exact_mod_cast p0
    have p1' : (0:ℝ) ≤ bp.err := by exact_mod_cast p1
    obtain ⟨cap, fin⟩ := rounded_sound hM0 hM1 h
      (r := p.exact (fun i => dec (x i)) * q.exact (fun i => dec (x i)))
      (x := dec (p.float x) * dec (q.float x))
      (by
        rw [abs_mul]
        refine (mul_le_mul ps qs (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
        push_cast
        rw [zpow_add₀ M0.ne']
        ring)
      (by
        obtain ⟨P, hP⟩ : ∃ P, P = p.exact (fun i => dec (x i)) := ⟨_, rfl⟩
        obtain ⟨Q, hQ⟩ : ∃ Q, Q = q.exact (fun i => dec (x i)) := ⟨_, rfl⟩
        rw [← hP] at ps pe ⊢
        rw [← hQ] at qs qe ⊢
        rw [show dec (p.float x) * dec (q.float x) - P * Q = P * (dec (q.float x) - Q) +
          (dec (p.float x) - P) * Q + (dec (p.float x) - P) * (dec (q.float x) - Q) by ring]
        refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
        rw [abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul ps qe (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul pe qs (abs_nonneg _) (by positivity)
        have h3 := mul_le_mul pe qe (abs_nonneg _) (by positivity)
        refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
        push_cast
        rw [zpow_add₀ M0.ne']
        ring)
    obtain ⟨f1, d1⟩ := mul_ok _ _ pf qf cap
    exact fin _ f1 d1
  | div p i ihp =>
    simp only [analyze, Option.bind_eq_some_iff] at h
    obtain ⟨bp, hp, r, hr, h⟩ := h
    split_ifs at h with c
    obtain ⟨p0, p1, pf, ps, pe⟩ := ihp hl bp hp
    obtain ⟨qf, -, ql⟩ := hx i r hr
    have c' : (0:ℝ) < r.low := by exact_mod_cast c
    have q0 : 0 < |dec (x i)| := lt_of_lt_of_le c' ql
    have ne : dec (x i) ≠ 0 := abs_pos.mp q0
    have shrink (y B : ℝ) (hy : |y| ≤ B) : |y / dec (x i)| ≤ B / r.low := by
      rw [abs_div]
      exact div_le_div₀ ((abs_nonneg _).trans hy) hy c' ql
    obtain ⟨cap, fin⟩ := rounded_sound hM0 hM1 h
      (r := p.exact (fun i => dec (x i)) / dec (x i)) (x := dec (p.float x) / dec (x i))
      ((shrink _ _ ps).trans (le_of_eq (by push_cast; ring)))
      (by
        rw [← sub_div]
        exact (shrink _ _ pe).trans (le_of_eq (by push_cast; ring)))
    obtain ⟨f1, d1⟩ := div_ok _ _ pf qf ne cap
    exact fin _ f1 d1

/-- The inputs of a program as a list. -/
def args (xs : List Float) (i : Nat) : Float := xs.getD i 0

/-- Every input is within its range. -/
def AllWithin (M : ℝ) : List Range → List Float → Prop
  | [], _ => True
  | r :: rs, x :: xs => Within r M x ∧ AllWithin M rs xs
  | _ :: _, [] => False

theorem AllWithin.get {M : ℝ} : ∀ {rs : List Range} {xs : List Float}, AllWithin M rs xs →
    ∀ i r, rs[i]? = some r → Within r M (args xs i)
  | [], _, _, i, r, h => by simp at h
  | r :: rs, [], h, _, _, _ => h.elim
  | r :: rs, x :: xs, h, 0, r', e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    subst e
    exact h.1
  | r :: rs, x :: xs, h, i+1, r', e => by
    have := h.2.get i r' (by simpa using e)
    simpa [args] using this

/-- `true` when the calculator finds a rounding constant of at most `C` for a result of degree `d`. -/
def check (rs : List Range) (f : Formula) (d : Int) (C : ℚ) : Bool :=
  match analyze rs f with
  | some b => decide (b.deg = d ∧ b.err ≤ C)
  | none => false

/-- **Use this one.** The last hypothesis is proved by letting Lean compute: `by decide +kernel`. -/
theorem rounding_bound (rs : List Range) (xs : List Float) (f : Formula) (M : ℝ) (d : Int) (C : ℚ)
    (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2^100) (hx : AllWithin M rs xs) (hl : f.Literals)
    (hC : check rs f d C = true) :
    Fin64 (f.float (args xs)) ∧
      |dec (f.float (args xs)) - f.exact fun i => dec (args xs i)| ≤ C * (1/2^53 * M^d) := by
  unfold check at hC
  split at hC
  case h_2 => simp at hC
  case h_1 b hb =>
    obtain ⟨hd, he⟩ := of_decide_eq_true hC
    obtain ⟨-, -, h1, -, h2⟩ := analyze_sound rs (args xs) M hM0 hM1 hx.get f hl b hb
    have M0 : 0 ≤ M := le_trans (by positivity) hM0
    refine ⟨h1, h2.trans ?_⟩
    rw [hd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)

end FluxWitnessP7
