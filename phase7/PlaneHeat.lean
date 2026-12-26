import LineEquation

/-! Total error for the heat equation in two dimensions, `u_t = D (u_xx + u_yy)`, on a periodic
rectangle. -/

set_option autoImplicit false
set_option exponentiation.threshold 3000

namespace FluxWitnessP7
open Set heat_grid_bridge FluxWitnessP3 FluxWitnessP6
open FluxWitnessP2 (dec Fin64)

theorem within_half {M : ℝ} {c : Float} (f : Fin64 c) (h : |dec c| ≤ 1/2) :
    Within ⟨1/2, 0, 0⟩ M c := ⟨f, by simpa using h, by simp⟩

/-- **Rounding of one cell. The number 22 is computed by Lean from the program.** -/
theorem plane_rounding {p q u w e s n : Float} {M : ℝ} (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2^100)
    (hp : Fin64 p ∧ |dec p| ≤ 1/2) (hq : Fin64 q ∧ |dec q| ≤ 1/2) (hu : Fin64 u ∧ |dec u| ≤ M)
    (hw : Fin64 w ∧ |dec w| ≤ M) (he : Fin64 e ∧ |dec e| ≤ M) (hs : Fin64 s ∧ |dec s| ≤ M)
    (hn : Fin64 n ∧ |dec n| ≤ M) :
    Fin64 (planeCell p q u w e s n) ∧
      |dec (planeCell p q u w e s n) - (dec u + (dec p * ((dec w - dec u) + (dec e - dec u)) +
        dec q * ((dec s - dec u) + (dec n - dec u))))| ≤ 22 * (1/2^53 * M) := by
  have h := rounding_bound
    [⟨1/2,0,0⟩, ⟨1/2,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] [p, q, u, w, e, s, n]
    (formula% planeCell) M 1 22 hM0 hM1
    ⟨within_half hp.1 hp.2, within_half hq.1 hq.2, within_cell hu.1 hu.2, within_cell hw.1 hw.2,
      within_cell he.1 he.2, within_cell hs.1 hs.2, within_cell hn.1 hn.2, trivial⟩
    (by simp [Formula.Literals]) (by decide +kernel)
  rw [zpow_one] at h
  exact_mod_cast h

/-- Row and column of a cell, and the cell at a given row and column. -/
def row {a b : Nat} (i : Fin (a * b)) : Fin a :=
  ⟨i.val / b, Nat.div_lt_of_lt_mul (i.isLt.trans_eq (Nat.mul_comm a b))⟩

def col {a b : Nat} (i : Fin (a * b)) : Fin b :=
  ⟨i.val % b, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
    subst h
    exact absurd i.isLt (by simp))⟩

def place {a b : Nat} (r : Fin a) (c : Fin b) : Fin (a * b) :=
  ⟨r.val * b + c.val, by
    calc r.val * b + c.val < r.val * b + b := Nat.add_lt_add_left c.isLt _
      _ = (r.val + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right _ r.isLt⟩

theorem row_place {a b : Nat} (r : Fin a) (c : Fin b) : row (place r c) = r := by
  apply Fin.ext
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) c.isLt
  simp only [row, place]
  rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt c.isLt, Nat.add_zero]

theorem col_place {a b : Nat} (r : Fin a) (c : Fin b) : col (place r c) = c := by
  apply Fin.ext
  simp only [col, place]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

/-- The step in exact arithmetic. -/
noncomputable def planeExact {a b : Nat} (p q : ℝ) (v : Fin (a * b) → ℝ) (i : Fin (a * b)) : ℝ :=
  v i + (p * ((v (place (prev (row i)) (col i)) - v i) + (v (place (next (row i)) (col i)) - v i)) +
    q * ((v (place (row i) (prev (col i))) - v i) + (v (place (row i) (next (col i))) - v i)))

theorem plane_stable {a b : Nat} (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 2 * p + 2 * q ≤ 1)
    (v v' : Fin (a * b) → ℝ) (e : ℝ) (he : ∀ i, |v i - v' i| ≤ e) (i : Fin (a * b)) :
    |planeExact p q v i - planeExact p q v' i| ≤ 1 * e := by
  unfold planeExact
  have h0 := abs_le.mp (he i)
  have h1 := abs_le.mp (he (place (prev (row i)) (col i)))
  have h2 := abs_le.mp (he (place (next (row i)) (col i)))
  have h3 := abs_le.mp (he (place (row i) (prev (col i))))
  have h4 := abs_le.mp (he (place (row i) (next (col i))))
  have r : 0 ≤ 1 - 2 * p - 2 * q := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h0.1 r, mul_le_mul_of_nonneg_left h1.1 hp,
      mul_le_mul_of_nonneg_left h2.1 hp, mul_le_mul_of_nonneg_left h3.1 hq,
      mul_le_mul_of_nonneg_left h4.1 hq]
  · nlinarith [mul_le_mul_of_nonneg_left h0.2 r, mul_le_mul_of_nonneg_left h1.2 hp,
      mul_le_mul_of_nonneg_left h2.2 hp, mul_le_mul_of_nonneg_left h3.2 hq,
      mul_le_mul_of_nonneg_left h4.2 hq]

/-- A smooth solution on `[0, T]`, periodic with lengths `Lx` and `Ly`. -/
structure PlaneSolution (Lx Ly T D : ℝ) (U Ut Utt X1 X2 X3 X4 Y1 Y2 Y3 Y4 : ℝ → ℝ → ℝ → ℝ)
    (A Bx By Btt : ℝ) : Prop where
  perx : ∀ t y x, U (x + Lx) y t = U x y t
  pery : ∀ t x y, U x (y + Ly) t = U x y t
  dt : ∀ x y, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => U x y s) (Ut x y t) t
  dtt : ∀ x y, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => Ut x y s) (Utt x y t) t
  x1 : ∀ t ∈ Icc 0 T, ∀ y x, HasDerivAt (fun z => U z y t) (X1 x y t) x
  x2 : ∀ t ∈ Icc 0 T, ∀ y x, HasDerivAt (fun z => X1 z y t) (X2 x y t) x
  x3 : ∀ t ∈ Icc 0 T, ∀ y x, HasDerivAt (fun z => X2 z y t) (X3 x y t) x
  x4 : ∀ t ∈ Icc 0 T, ∀ y x, HasDerivAt (fun z => X3 z y t) (X4 x y t) x
  y1 : ∀ t ∈ Icc 0 T, ∀ x y, HasDerivAt (fun z => U x z t) (Y1 x y t) y
  y2 : ∀ t ∈ Icc 0 T, ∀ x y, HasDerivAt (fun z => Y1 x z t) (Y2 x y t) y
  y3 : ∀ t ∈ Icc 0 T, ∀ x y, HasDerivAt (fun z => Y2 x z t) (Y3 x y t) y
  y4 : ∀ t ∈ Icc 0 T, ∀ x y, HasDerivAt (fun z => Y3 x z t) (Y4 x y t) y
  size : ∀ x y, ∀ t ∈ Icc 0 T, |U x y t| ≤ A
  bx : ∀ x y, ∀ t ∈ Icc 0 T, |X4 x y t| ≤ Bx
  bY : ∀ x y, ∀ t ∈ Icc 0 T, |Y4 x y t| ≤ By
  btt : ∀ x y, ∀ t ∈ Icc 0 T, |Utt x y t| ≤ Btt
  eq : ∀ x y, ∀ t ∈ Icc 0 T, Ut x y t = D * (X2 x y t + Y2 x y t)

/-- Method error of one step. -/
noncomputable def planeDefect (τ hx hy D A Bx By Btt ω : ℝ) : ℝ :=
  τ^2 * Btt/2 + τ * D * (hx^2 * Bx/12 + hy^2 * By/12) + 8 * ω * A

set_option maxHeartbeats 800000 in
/-- **Total error of the two-dimensional heat solver.** -/
theorem plane_error {a b : Nat} (ha : 0 < a) (hb : 0 < b) (K : Nat) (hK : (K:ℝ) ≤ 10^13)
    (Lx Ly T D : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly) (hD : 0 ≤ D)
    (U Ut Utt X1 X2 X3 X4 Y1 Y2 Y3 Y4 : ℝ → ℝ → ℝ → ℝ) (A Bx By Btt ω eps0 : ℝ)
    (sol : PlaneSolution Lx Ly T D U Ut Utt X1 X2 X3 X4 Y1 Y2 Y3 Y4 A Bx By Btt)
    (τ : Nat → ℝ) (hτ : ∀ k, 0 ≤ τ k) (hT : clock τ K ≤ T) (hω : 0 ≤ ω) (he0 : 0 ≤ eps0)
    (p q : Nat → Float) (hp : ∀ k, k < K → Fin64 (p k) ∧ 0 ≤ dec (p k))
    (hq : ∀ k, k < K → Fin64 (q k) ∧ 0 ≤ dec (q k))
    (stable : ∀ k, k < K → 2 * dec (p k) + 2 * dec (q k) ≤ 1)
    (gp : ∀ k, k < K → |dec (p k) - τ k * D/(Lx/a)^2| ≤ ω)
    (gq : ∀ k, k < K → |dec (q k) - τ k * D/(Ly/b)^2| ≤ ω)
    (u : Array Float) (hs : u.size = a * b) (hfin : AllFinite (a * b) u)
    (hinit : ∀ i : Fin (a * b), |val u i - U (cell (Lx/a) (row i)) (cell (Ly/b) (col i)) 0| ≤ eps0)
    (E : ℝ) (hE : E = eps0 +
      ∑ k ∈ Finset.range K, planeDefect (τ k) (Lx/a) (Ly/b) D A Bx By Btt ω)
    (hA0 : 1/2^100 ≤ A) (hA1 : A + E ≤ 2^99) :
    (steps (fun k => planeStep a b (p k) (q k)) K u).size = a * b ∧
      AllFinite (a * b) (steps (fun k => planeStep a b (p k) (q k)) K u) ∧ ∀ i : Fin (a * b),
        |val (steps (fun k => planeStep a b (p k) (q k)) K u) i -
          U (cell (Lx/a) (row i)) (cell (Ly/b) (col i)) (clock τ K)| ≤
            E + 44 * K * (A + E) / 2^53 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hx : 0 < Lx/a := div_pos hLx ha'
  have hy : 0 < Ly/b := div_pos hLy hb'
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA0
  have mono {j k : Nat} (h : j ≤ k) : clock τ j ≤ clock τ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ => hτ j
  have c0 (k : Nat) : 0 ≤ clock τ k := Finset.sum_nonneg fun j _ => hτ j
  have time (k : Nat) (hk : k ≤ K) : clock τ k ∈ Icc 0 T := ⟨c0 k, (mono hk).trans hT⟩
  have Bx0 : 0 ≤ Bx := (abs_nonneg _).trans (sol.bx 0 0 _ (time 0 (Nat.zero_le _)))
  have By0 : 0 ≤ By := (abs_nonneg _).trans (sol.bY 0 0 _ (time 0 (Nat.zero_le _)))
  have Bt0 : 0 ≤ Btt := (abs_nonneg _).trans (sol.btt 0 0 _ (time 0 (Nat.zero_le _)))
  have δ0 (k : Nat) : 0 ≤ planeDefect (τ k) (Lx/a) (Ly/b) D A Bx By Btt ω := by
    have := hτ k
    unfold planeDefect
    positivity
  have E0 : 0 ≤ E := by
    rw [hE]
    exact add_nonneg he0 (Finset.sum_nonneg fun j _ => δ0 j)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (A + E) := ⟨_, rfl⟩
  have M0 : 1/2^100 ≤ M := by linarith
  have M1 : M ≤ 2^100 := by
    have : (2:ℝ) * 2^99 = 2^100 := by norm_num
    linarith
  have total : K * (22 * (1/2^53 * M)) = 44 * K * (A + E) / 2^53 := by
    rw [hM]
    ring
  have fits : 44 * K * (A + E) / 2^53 ≤ A + E := by
    rw [div_le_iff₀ (by positivity)]
    have : (44:ℝ) * 10^13 ≤ 2^53 := by norm_num
    have h1 : 44 * (K:ℝ) ≤ 2^53 := by linarith
    nlinarith
  have half (k : Nat) (hk : k < K) : |dec (p k)| ≤ 1/2 ∧ |dec (q k)| ≤ 1/2 := by
    have h1 := (hp k hk).2
    have h2 := (hq k hk).2
    have h3 := stable k hk
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    constructor <;> linarith
  have main := total_error (n := a * b) (fun k => planeStep a b (p k) (q k))
    (fun k => planeExact (dec (p k)) (dec (q k)))
    (fun k i => U (cell (Lx/a) (row i)) (cell (Ly/b) (col i)) (clock τ k)) K A M 1
    (22 * (1/2^53 * M)) eps0 (fun k => planeDefect (τ k) (Lx/a) (Ly/b) D A Bx By Btt ω) le_rfl
    (by have : 0 ≤ M := by linarith
        positivity) he0 δ0
    (fun k hk v hv fv bv => by
      have at' (i : Fin (a * b)) : (planeStep a b (p k) (q k) v).getD i.val 0 =
          planeCell (p k) (q k) (v.getD i.val 0) (v.getD (place (prev (row i)) (col i)).val 0)
            (v.getD (place (next (row i)) (col i)).val 0) (v.getD (place (row i) (prev (col i))).val 0)
            (v.getD (place (row i) (next (col i))).val 0) := by
        unfold planeStep
        rw [FluxWitnessP2.getD_ofFn _ i.val (by rw [hv]; exact i.isLt)]
        rfl
      have key (i : Fin (a * b)) := plane_rounding (M := M) M0 M1 ⟨(hp k hk).1, (half k hk).1⟩
        ⟨(hq k hk).1, (half k hk).2⟩ ⟨fv i, bv i⟩ ⟨fv (place (prev (row i)) (col i)), bv _⟩
        ⟨fv (place (next (row i)) (col i)), bv _⟩ ⟨fv (place (row i) (prev (col i))), bv _⟩
        ⟨fv (place (row i) (next (col i))), bv _⟩
      refine ⟨by simpa [planeStep] using hv, fun i => ?_, fun i => ?_⟩
      · rw [at' i]
        exact (key i).1
      · unfold val
        rw [at' i]
        exact (key i).2)
    (fun k hk v v' e _ _ he i =>
      plane_stable _ _ (hp k hk).2 (hq k hk).2 (stable k hk) v v' e he i)
    (fun k hk i => by
      have tk := time k hk.le
      have tk1 := time (k+1) hk
      have next1 : clock τ (k+1) = clock τ k + τ k := Finset.sum_range_succ _ _
      obtain ⟨x, hx'⟩ : ∃ x, x = cell (Lx/a) (row i) := ⟨_, rfl⟩
      obtain ⟨y, hy'⟩ : ∃ y, y = cell (Ly/b) (col i) := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, t = clock τ k := ⟨_, rfl⟩
      have nx := next_value (fun z => U z y t) Lx (fun z => sol.perx _ _ z) (row i)
      have px := prev_value' (fun z => U z y t) Lx (fun z => sol.perx _ _ z) (row i)
      have ny := next_value (fun z => U x z t) Ly (fun z => sol.pery _ _ z) (col i)
      have py := prev_value' (fun z => U x z t) Ly (fun z => sol.pery _ _ z) (col i)
      rw [← hx'] at nx px
      rw [← hy'] at ny py
      unfold planeExact
      dsimp only
      simp only [row_place, col_place]
      rw [next1, ← hx', ← hy', ← ht, nx, px, ny, py]
      rw [← ht] at tk
      have s1 := taylor_second (fun z => U z y t) _ _ _ _ x (Lx/a) Bx hx.le (sol.x1 t tk y)
        (sol.x2 t tk y) (sol.x3 t tk y) (sol.x4 t tk y) (fun z => sol.bx z y t tk)
      have s2 := taylor_second (fun z => U x z t) _ _ _ _ y (Ly/b) By hy.le (sol.y1 t tk x)
        (sol.y2 t tk x) (sol.y3 t tk x) (sol.y4 t tk x) (fun z => sol.bY x z t tk)
      have inside (s : ℝ) (hs : s ∈ Icc t (t + τ k)) : s ∈ Icc 0 T :=
        ⟨tk.1.trans hs.1, hs.2.trans (by rw [ht, ← next1]; exact tk1.2)⟩
      have t1 := taylor_one (fun s => U x y s) _ _ t (τ k) Btt (hτ k)
        (fun s hs => sol.dt x y s (inside s hs)) (fun s hs => sol.dtt x y s (inside s hs))
        (fun s hs => sol.btt x y s (inside s hs))
      rw [sol.eq x y t tk] at t1
      have z0 := sol.size x y t tk
      have z1 := sol.size (x + Lx/a) y t tk
      have z2 := sol.size (x - Lx/a) y t tk
      have z3 := sol.size x (y + Ly/b) t tk
      have z4 := sol.size x (y - Ly/b) t tk
      have g1 := gp k hk
      have g2 := gq k hk
      obtain ⟨P, hP⟩ : ∃ P, P = dec (p k) := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = dec (q k) := ⟨_, rfl⟩
      rw [← hP] at g1 ⊢
      rw [← hQ] at g2 ⊢
      obtain ⟨u0, e0⟩ : ∃ r, r = U x y t := ⟨_, rfl⟩
      obtain ⟨u1, e1⟩ : ∃ r, r = U (x + Lx/a) y t := ⟨_, rfl⟩
      obtain ⟨u2, e2⟩ : ∃ r, r = U (x - Lx/a) y t := ⟨_, rfl⟩
      obtain ⟨u3, e3⟩ : ∃ r, r = U x (y + Ly/b) t := ⟨_, rfl⟩
      obtain ⟨u4, e4⟩ : ∃ r, r = U x (y - Ly/b) t := ⟨_, rfl⟩
      rw [← e0, ← e1, ← e2] at s1
      rw [← e0, ← e3, ← e4] at s2
      rw [← e0] at t1 z0
      rw [← e1] at z1
      rw [← e2] at z2
      rw [← e3] at z3
      rw [← e4] at z4
      rw [← e0, ← e1, ← e2, ← e3, ← e4]
      have four (r s : ℝ) (hr : |r| ≤ A) (hs : |s| ≤ A) : |(s - u0) + (r - u0)| ≤ 4 * A := by
        have h0 := abs_le.mp z0
        have h1 := abs_le.mp hr
        have h2 := abs_le.mp hs
        rw [abs_le]
        constructor <;> linarith
      have q1 : |(P - τ k * D/(Lx/a)^2) * ((u2 - u0) + (u1 - u0))| ≤ ω * (4 * A) := by
        rw [abs_mul]
        exact mul_le_mul g1 (four _ _ z1 z2) (abs_nonneg _) hω
      have q2 : |(Q - τ k * D/(Ly/b)^2) * ((u4 - u0) + (u3 - u0))| ≤ ω * (4 * A) := by
        rw [abs_mul]
        exact mul_le_mul g2 (four _ _ z3 z4) (abs_nonneg _) hω
      have cx : 0 ≤ τ k * D/(Lx/a)^2 := div_nonneg (mul_nonneg (hτ k) hD) (by positivity)
      have cy : 0 ≤ τ k * D/(Ly/b)^2 := div_nonneg (mul_nonneg (hτ k) hD) (by positivity)
      have w1 := mul_le_mul_of_nonneg_left s1 cx
      have w2 := mul_le_mul_of_nonneg_left s2 cy
      rw [← abs_of_nonneg cx, ← abs_mul, abs_of_nonneg cx] at w1
      rw [← abs_of_nonneg cy, ← abs_mul, abs_of_nonneg cy] at w2
      have b1 : τ k * D/(Lx/a)^2 * (Bx * (Lx/a)^4/12) = τ k * D * ((Lx/a)^2 * Bx/12) := by field_simp
      have b2 : τ k * D/(Ly/b)^2 * (By * (Ly/b)^4/12) = τ k * D * ((Ly/b)^2 * By/12) := by field_simp
      have m1 : τ k * D/(Lx/a)^2 * (u1 + u2 - 2 * u0 - (Lx/a)^2 * X2 x y t) =
          τ k * D/(Lx/a)^2 * ((u2 - u0) + (u1 - u0)) - τ k * D * X2 x y t := by
        field_simp
        ring
      have m2 : τ k * D/(Ly/b)^2 * (u3 + u4 - 2 * u0 - (Ly/b)^2 * Y2 x y t) =
          τ k * D/(Ly/b)^2 * ((u4 - u0) + (u3 - u0)) - τ k * D * Y2 x y t := by
        field_simp
        ring
      rw [b1, m1] at w1
      rw [b2, m2] at w2
      unfold planeDefect
      obtain ⟨w11, w12⟩ := abs_le.mp w1
      obtain ⟨w21, w22⟩ := abs_le.mp w2
      obtain ⟨q11, q12⟩ := abs_le.mp q1
      obtain ⟨q21, q22⟩ := abs_le.mp q2
      obtain ⟨t11, t12⟩ := abs_le.mp t1
      rw [abs_le]
      constructor <;> linarith)
    (fun k hk i => sol.size _ _ _ (time k hk)) u hs hfin (fun i => by simpa [clock] using hinit i)
    (by
      rw [one_pow, one_mul, ← hE, total, hM]
      linarith) K le_rfl
  rw [← steps_eq, one_pow, one_mul, ← hE, total] at main
  exact main

end FluxWitnessP7
