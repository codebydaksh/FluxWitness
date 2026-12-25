import HeatSolver
import StepAgreement
import WiderInitial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The 400 stored starting values are within `10⁻¹⁵` of `1 + (1/2) cos(π(2i+1)/800)`.

The point `exp(iθ)` is carried from cell to cell by one rotation of angle `π/400`, held in integers
scaled by `2^100`. Each rotation adds a proved error below `10⁻²⁰ + 2 * 2^(-100)`. The Lean kernel
then compares the 400 stored doubles with the 400 integers. No floating-point cosine is used. -/

set_option autoImplicit false

namespace FluxWitnessP2
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.FloatFormat
open FluxWitnessR1 (asLib)

/-- Scale of the integer approximations. -/
def S : Int := 2 ^ 100
/-- `cos (π/400)` and `sin (π/400)`, scaled. -/
def wc : Int := 1267611502898134627909785919072
def ws : Int := 9956002175707946752787976085
/-- `cos (π/800)` and `sin (π/800)`, scaled. -/
def zc : Int := 1267640825858022488084696922176
def zs : Int := 4978039471617363269031473924

/-- One rotation by `π/400` in scaled integers. -/
def rot (p : Int × Int) : Int × Int :=
  ((p.1 * wc - p.2 * ws) / S, (p.1 * ws + p.2 * wc) / S)

def orbit : Nat → Int × Int
  | 0 => (zc, zs)
  | k+1 => rot (orbit k)

/-- The complex number held by a scaled pair. -/
noncomputable def cplx (p : Int × Int) : ℂ := ⟨(p.1 : ℝ) / 2^100, (p.2 : ℝ) / 2^100⟩

theorem taylor_point (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1/100) :
    ‖Complex.exp (Complex.I * q) -
      (⟨1 - q^2/2 + q^4/24 - q^6/720 + q^8/40320,
        q - q^3/6 + q^5/120 - q^7/5040 + q^9/362880⟩ : ℂ)‖ ≤ 1/10^25 := by
  have hn : ‖Complex.I * (q : ℂ)‖ = q := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  have hb := Complex.exp_bound (x := Complex.I * q) (by rw [hn]; linarith) (n := 10) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 10, (Complex.I * (q : ℂ)) ^ m / (m.factorial : ℂ)) =
      (⟨1 - q^2/2 + q^4/24 - q^6/720 + q^8/40320,
        q - q^3/6 + q^5/120 - q^7/5040 + q^9/362880⟩ : ℂ) := by
    have e2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have e3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, e2]; ring
    have e4 : Complex.I ^ 4 = 1 := by rw [pow_succ, e3]; ring_nf; rw [e2]; ring
    have e5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, e4]; ring
    have e6 : Complex.I ^ 6 = -1 := by rw [pow_succ, e5]; ring_nf; rw [e2]
    have e7 : Complex.I ^ 7 = -Complex.I := by rw [pow_succ, e6]; ring
    have e8 : Complex.I ^ 8 = 1 := by rw [pow_succ, e7]; ring_nf; rw [e2]; ring
    have e9 : Complex.I ^ 9 = Complex.I := by rw [pow_succ, e8]; ring
    rw [Complex.mk_eq_add_mul_I]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, e2, e3, e4, e5, e6, e7,
      e8, e9, Nat.factorial]
    push_cast
    ring
  rw [hsum, hn] at hb
  refine hb.trans ?_
  have hp : q ^ 10 ≤ (1/100) ^ 10 := pow_le_pow_left₀ h0 h1 10
  have hc : (0:ℝ) ≤ ((Nat.succ 10 : ℕ) : ℝ) * (((Nat.factorial 10 : ℕ) : ℝ) * ((10 : ℕ) : ℝ))⁻¹ := by
    positivity
  refine (mul_le_mul_of_nonneg_right hp hc).trans ?_
  norm_num [Nat.factorial]

theorem exp_shift (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  have h1 : ‖Complex.exp (Complex.I * (b : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I b
  rw [h, norm_mul, h1, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem pi_point (n : ℝ) (hn : 400 ≤ n) (p : Int × Int)
    (hre : |(1 - (3.14159265358979323846/n)^2/2 + (3.14159265358979323846/n)^4/24
      - (3.14159265358979323846/n)^6/720 + (3.14159265358979323846/n)^8/40320)
      - (p.1:ℝ)/2^100| ≤ 1/10^24)
    (him : |(3.14159265358979323846/n - (3.14159265358979323846/n)^3/6
      + (3.14159265358979323846/n)^5/120 - (3.14159265358979323846/n)^7/5040
      + (3.14159265358979323846/n)^9/362880) - (p.2:ℝ)/2^100| ≤ 1/10^23) :
    ‖Complex.exp (Complex.I * ((Real.pi / n : ℝ) : ℂ)) - cplx p‖ ≤ 1/10^21 := by
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 3.14159265358979323846/n := ⟨_, rfl⟩
  rw [← hq] at hre him
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1/100 := by
    rw [hq, div_le_iff₀ hn0]
    norm_num
    linarith
  have hd : |Real.pi / n - q| ≤ 1/10^22 := by
    rw [hq, ← sub_div, abs_div, abs_of_pos hn0, div_le_iff₀ hn0, abs_le]
    have h1 := Real.pi_gt_d20
    have h2 := Real.pi_lt_d20
    norm_num at h1 h2 ⊢
    constructor <;> linarith
  have a1 := (exp_shift (Real.pi / n) q).trans hd
  have a2 := taylor_point q hq0 hq1
  have a3 : ‖(⟨1 - q^2/2 + q^4/24 - q^6/720 + q^8/40320,
        q - q^3/6 + q^5/120 - q^7/5040 + q^9/362880⟩ : ℂ) - cplx p‖ ≤ 2/10^23 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [cplx, Complex.sub_re, Complex.sub_im]
    refine (add_le_add hre him).trans ?_
    norm_num
  have t1 := norm_sub_le_norm_sub_add_norm_sub (Complex.exp (Complex.I * ((Real.pi / n : ℝ) : ℂ)))
    (Complex.exp (Complex.I * (q : ℂ))) (cplx p)
  have t2 := norm_sub_le_norm_sub_add_norm_sub (Complex.exp (Complex.I * (q : ℂ)))
    (⟨1 - q^2/2 + q^4/24 - q^6/720 + q^8/40320,
        q - q^3/6 + q^5/120 - q^7/5040 + q^9/362880⟩ : ℂ) (cplx p)
  refine t1.trans ((add_le_add a1 (t2.trans (add_le_add a2 a3))).trans ?_)
  norm_num

theorem w_point : ‖Complex.exp (Complex.I * ((Real.pi / 400 : ℝ) : ℂ)) - cplx (wc, ws)‖ ≤
    1/10^21 := by
  apply pi_point 400 (by norm_num) (wc, ws)
  · norm_num [wc, abs_le]
  · norm_num [ws, abs_le]

theorem z_point : ‖Complex.exp (Complex.I * ((Real.pi / 800 : ℝ) : ℂ)) - cplx (zc, zs)‖ ≤
    1/10^21 := by
  apply pi_point 800 (by norm_num) (zc, zs)
  · norm_num [zc, abs_le]
  · norm_num [zs, abs_le]

theorem w_norm : ‖cplx (wc, ws)‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  norm_num [cplx, wc, ws]

/-- Rounding one scaled rotation down to integers costs at most `2 * 2^(-100)`. -/
theorem rot_round (p : Int × Int) : ‖cplx p * cplx (wc, ws) - cplx (rot p)‖ ≤ 2 / 2^100 := by
  have hS : ((S : Int) : ℝ) = 2 ^ 100 := by norm_num [S]
  have fl (n : Int) : |(n : ℝ) / (2^100 * 2^100) - ((n / S : Int) : ℝ) / 2^100| ≤ 1 / 2^100 := by
    have h1 : n / S * S ≤ n := Int.ediv_mul_le n (by decide)
    have h2 : n < (n / S + 1) * S := Int.lt_ediv_add_one_mul_self n (by decide)
    have h1' : ((n / S : Int) : ℝ) * 2^100 ≤ n := by
      have h : ((n / S * S : Int) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      rw [Int.cast_mul, hS] at h
      exact h
    have h2' : (n : ℝ) ≤ (((n / S : Int) : ℝ) + 1) * 2^100 := by
      have h : (n : ℝ) ≤ (((n / S + 1) * S : Int) : ℝ) := by exact_mod_cast h2.le
      rw [Int.cast_mul, Int.cast_add, hS, Int.cast_one] at h
      exact h
    have e : (n : ℝ) / (2^100 * 2^100) - ((n / S : Int) : ℝ) / 2^100 =
        ((n : ℝ) - ((n / S : Int) : ℝ) * 2^100) / (2^100 * 2^100) := by
      field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hr := fl (p.1 * wc - p.2 * ws)
  have hi := fl (p.1 * ws + p.2 * wc)
  have er : (cplx p * cplx (wc, ws) - cplx (rot p)).re =
      ((p.1 * wc - p.2 * ws : Int) : ℝ) / (2^100 * 2^100) -
        (((p.1 * wc - p.2 * ws) / S : Int) : ℝ) / 2^100 := by
    simp only [cplx, rot, Complex.sub_re, Complex.mul_re]
    push_cast
    ring
  have ei : (cplx p * cplx (wc, ws) - cplx (rot p)).im =
      ((p.1 * ws + p.2 * wc : Int) : ℝ) / (2^100 * 2^100) -
        (((p.1 * ws + p.2 * wc) / S : Int) : ℝ) / 2^100 := by
    simp only [cplx, rot, Complex.sub_im, Complex.mul_im]
    push_cast
    ring
  rw [er, ei]
  calc _ ≤ 1 / 2^100 + 1 / 2^100 := add_le_add hr hi
    _ = 2 / 2^100 := by ring

theorem orbit_error (k : Nat) :
    ‖Complex.exp (Complex.I * ((Real.pi * (2 * (k:ℝ) + 1) / 800 : ℝ) : ℂ)) - cplx (orbit k)‖ ≤
      ((k:ℝ) + 1) / 10^20 := by
  induction k with
  | zero =>
    have h := z_point
    simp only [orbit, Nat.cast_zero]
    rw [show Real.pi * (2 * (0:ℝ) + 1) / 800 = Real.pi / 800 by ring]
    refine h.trans ?_
    norm_num
  | succ k ih =>
    obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp
      (Complex.I * ((Real.pi * (2 * (k:ℝ) + 1) / 800 : ℝ) : ℂ)) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = Complex.exp (Complex.I * ((Real.pi / 400 : ℝ) : ℂ)) := ⟨_, rfl⟩
    have hsplit : Complex.exp
        (Complex.I * ((Real.pi * (2 * ((k+1 : Nat):ℝ) + 1) / 800 : ℝ) : ℂ)) = z * w := by
      rw [hz, hw, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hz1 : ‖z‖ = 1 := by
      rw [hz, mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    have hw1 := w_point
    rw [← hw] at hw1
    rw [← hz] at ih
    have hr := rot_round (orbit k)
    rw [hsplit]
    change ‖z * w - cplx (rot (orbit k))‖ ≤ _
    have e : z * w - cplx (rot (orbit k)) = z * (w - cplx (wc, ws)) +
        (z - cplx (orbit k)) * cplx (wc, ws) +
        (cplx (orbit k) * cplx (wc, ws) - cplx (rot (orbit k))) := by ring
    rw [e]
    have n1 : ‖z * (w - cplx (wc, ws))‖ ≤ 1/10^21 := by
      rw [norm_mul, hz1, one_mul]
      exact hw1
    have n2 : ‖(z - cplx (orbit k)) * cplx (wc, ws)‖ ≤ ((k:ℝ) + 1) / 10^20 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) w_norm).trans ih
    refine (norm_add₃_le).trans ?_
    have hsmall : (2:ℝ) / 2^100 ≤ 1/10^21 := by norm_num
    have hsum := add_le_add (add_le_add n1 n2) (hr.trans hsmall)
    refine hsum.trans ?_
    push_cast
    have : (1:ℝ)/10^21 + 1/10^21 ≤ 1/10^20 := by norm_num
    have e2 : ((k:ℝ) + 1 + 1) / 10^20 = ((k:ℝ)+1)/10^20 + 1/10^20 := by ring
    rw [e2]
    linarith

/-- A stored value as an integer multiple of `2^(-60)`, when it is one. -/
def scaled60 (x : Model binary64) : Option Int :=
  match Model.toDyadic? x with
  | some d => if -60 ≤ d.exponent then
      some (d.signedSignificand * 2 ^ (d.exponent + 60).toNat) else none
  | none => none

theorem scaled60_spec (x : Model binary64) (n : Int) (h : scaled60 x = some n) :
    Model.toReal x = (n : ℝ) / 2^60 := by
  unfold scaled60 at h
  split at h
  · rename_i d hd
    split_ifs at h with he
    obtain rfl := Option.some.inj h
    rw [Model.toReal_eq, hd]
    obtain ⟨m, hm⟩ : ∃ m : Nat, m = (d.exponent + 60).toNat := ⟨_, rfl⟩
    have hexp : d.exponent = (m : Int) - 60 := by omega
    have hval : d.toReal = (d.signedSignificand : ℝ) * (2:ℝ) ^ d.exponent := rfl
    change d.toReal = _
    have hz : (2:ℝ) ^ ((m : Int) - 60) = 2 ^ m / 2 ^ 60 := by
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      norm_num
    rw [hval, ← hm, hexp, hz, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  · exact absurd h (by simp)

/-- The 400 stored starting values, as doubles. -/
def startValues : Array Float := _root_.start.map Float.ofBits

/-- Integer form of `|value - (1 + orbit/2)| ≤ 9 * 10⁻¹⁶`. -/
def cellCheck (i : Fin 400) : Bool :=
  match scaled60 (asLib (startValues.getD i.val 0)) with
  | some n => decide (|2 * S * n - 2^60 * ((orbit i.val).1 + 2 * S)| * 10^16 ≤ 9 * (2^60 * (2 * S)))
  | none => false

theorem all_cells : ∀ i : Fin 400, cellCheck i = true := by decide +kernel

theorem startValues_size : startValues.size = 400 := by decide +kernel

theorem startValues_finite :
    ∀ i : Fin 400, Model.isFinite (asLib (startValues.getD i.val 0)) = true := by decide +kernel

/-- **The stored starting values meet the `10⁻¹⁵` cosine budget.** -/
theorem startValues_cosine (i : Fin 400) :
    |Model.toReal (asLib (startValues.getD i.val 0)) -
      (1/2 * Real.cos (Real.pi * (2 * (i.val : ℝ) + 1) / 800) + 1)| ≤
        FluxWitness400.initialBudgetWide := by
  have hc := all_cells i
  unfold cellCheck at hc
  split at hc
  · rename_i n hn
    have hc' := of_decide_eq_true hc
    rw [scaled60_spec _ n hn]
    have hcast : |2 * (2:ℝ)^100 * n - 2^60 * (((orbit i.val).1 : ℝ) + 2 * 2^100)| * 10^16 ≤
        9 * (2^60 * (2 * 2^100)) := by
      have h : ((|2 * S * n - 2^60 * ((orbit i.val).1 + 2 * S)| * 10^16 : Int) : ℝ) ≤
          ((9 * (2^60 * (2 * S)) : Int) : ℝ) := by exact_mod_cast hc'
      push_cast at h
      rw [show ((S : Int) : ℝ) = 2 ^ 100 by norm_num [S]] at h
      norm_num at h ⊢
      exact h
    have h1 : |(n:ℝ)/2^60 - (((orbit i.val).1 : ℝ)/2^100/2 + 1)| ≤ 9/10^16 := by
      have e : (n:ℝ)/2^60 - (((orbit i.val).1 : ℝ)/2^100/2 + 1) =
          (2 * (2:ℝ)^100 * n - 2^60 * (((orbit i.val).1 : ℝ) + 2 * 2^100)) /
            (2^60 * (2 * 2^100)) := by
        field_simp
      rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^60 * (2 * 2^100)),
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact hcast
    have ho := orbit_error i.val
    have hre := (Complex.abs_re_le_norm _).trans ho
    have hcos : (Complex.exp
        (Complex.I * ((Real.pi * (2 * (i.val:ℝ) + 1) / 800 : ℝ) : ℂ))).re =
        Real.cos (Real.pi * (2 * (i.val:ℝ) + 1) / 800) := by
      rw [mul_comm]
      exact Complex.exp_ofReal_mul_I_re _
    rw [Complex.sub_re, hcos] at hre
    change |_ - ((orbit i.val).1 : ℝ)/2^100| ≤ _ at hre
    have hi : ((i.val : ℝ) + 1) / 10^20 ≤ 400 / 10^20 := by
      have : ((i.val + 1 : Nat) : ℝ) ≤ ((400 : Nat) : ℝ) := by exact_mod_cast i.isLt
      push_cast at this
      gcongr
    have h2 := abs_le.mp (hre.trans hi)
    have h3 := abs_le.mp h1
    unfold FluxWitness400.initialBudgetWide
    norm_num at h2 h3 ⊢
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · exact absurd hc (by simp)

end FluxWitnessP2


