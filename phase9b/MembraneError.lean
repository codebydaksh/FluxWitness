import PlaneKernel
import MembraneSolver
import PlaneHeat

/-! Total error of the floating-point solver for the wave equation in two dimensions. -/

set_option autoImplicit false
set_option exponentiation.threshold 3000

namespace FluxWitnessP9b
open Set FluxWitnessP7
open FluxWitnessP2 (dec Fin64 half_ok getD_ofFn)
open FluxWitnessP6 (prev)
open heat_grid_bridge

theorem unit_mul {p q : ℝ} (hp : p ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ 1) : p * q ≤ 1 :=
  (mul_le_mul hp hq hq0 zero_le_one).trans_eq (one_mul 1)

/-! ### Rounding, computed by Lean from the program -/

theorem membrane_rounding {r q p w e s n : Float} {M : ℝ} (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2^100)
    (hr : Fin64 r ∧ |dec r| ≤ 1) (hq : Fin64 q ∧ |dec q| ≤ 1) (hp : Fin64 p ∧ |dec p| ≤ M)
    (hw : Fin64 w ∧ |dec w| ≤ M) (he : Fin64 e ∧ |dec e| ≤ M) (hs : Fin64 s ∧ |dec s| ≤ M)
    (hn : Fin64 n ∧ |dec n| ≤ M) :
    Fin64 (membraneCell r q p w e s n) ∧ |dec (membraneCell r q p w e s n) -
      (dec r * (dec w + dec e) + dec q * (dec s + dec n) - dec p)| ≤ 18 * (1/2^53 * M) := by
  have h := rounding_bound [⟨1,0,0⟩, ⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩]
    [r, q, p, w, e, s, n] (formula% membraneCell) M 1 18 hM0 hM1
    ⟨within_unit rfl hr.1 hr.2, within_unit rfl hq.1 hq.2, within_cell hp.1 hp.2, within_cell hw.1 hw.2,
      within_cell he.1 he.2, within_cell hs.1 hs.2, within_cell hn.1 hn.2, trivial⟩
    (by simp [Formula.Literals]) (by decide +kernel)
  rw [zpow_one] at h
  exact_mod_cast h

theorem start_rounding {r q v w e s n : Float} {M : ℝ} (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2^100)
    (hr : Fin64 r ∧ |dec r| ≤ 1) (hq : Fin64 q ∧ |dec q| ≤ 1) (hv : Fin64 v ∧ |dec v| ≤ M)
    (hw : Fin64 w ∧ |dec w| ≤ M) (he : Fin64 e ∧ |dec e| ≤ M) (hs : Fin64 s ∧ |dec s| ≤ M)
    (hn : Fin64 n ∧ |dec n| ≤ M) :
    Fin64 (startCell r q v w e s n) ∧ |dec (startCell r q v w e s n) -
      (1/2 * (dec r * (dec w + dec e) + dec q * (dec s + dec n)) + dec v)| ≤ 18 * (1/2^53 * M) := by
  have h := rounding_bound [⟨1,0,0⟩, ⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩]
    [r, q, v, w, e, s, n] (formula% startCell) M 1 18 hM0 hM1
    ⟨within_unit rfl hr.1 hr.2, within_unit rfl hq.1 hq.2, within_cell hv.1 hv.2, within_cell hw.1 hw.2,
      within_cell he.1 he.2, within_cell hs.1 hs.2, within_cell hn.1 hn.2, trivial⟩
    (by
      simp only [Formula.Literals, and_true]
      exact ⟨half_ok.1, by rw [half_ok.2]; norm_num⟩) (by decide +kernel)
  rw [zpow_one] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [Formula.exact] at h2
  norm_num at h2 ⊢
  exact h2

/-! ### The periodic grid -/

theorem next_prev {n : Nat} (i : Fin n) : next (prev i) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [next, prev]
  rcases Nat.eq_zero_or_pos i.val with h | h
  · have e : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h, Nat.zero_add, e, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have e : (i.val - 1) % n = i.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right, e,
      show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

theorem prev_next {n : Nat} (i : Fin n) : prev (next i) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [next, prev]
  by_cases h : i.val + 1 = n
  · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n), show i.val + 1 + n - 1 = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- One place around the circle. -/
def turn (n : Nat) : Equiv.Perm (Fin n) := ⟨next, prev, prev_next, next_prev⟩

/-- Shifts of the rows and of the columns. -/
def rows (a b : Nat) : Equiv.Perm (Fin a × Fin b) := (turn a).prodCongr (Equiv.refl _)
def cols (a b : Nat) : Equiv.Perm (Fin a × Fin b) := (Equiv.refl _).prodCongr (turn b)

theorem rows_cols (a b : Nat) : Commute (rows a b) (cols a b) := Equiv.ext fun _ => rfl

/-- The stored number at row `x.1` and column `x.2` after `k` steps. -/
def stored {a b : Nat} (r q : Float) (v u : Array Float) (k : Nat) (x : Fin a × Fin b) : Float :=
  (membrane a b r q v u k).getD (x.1.val * b + x.2.val) 0

theorem grid_get {a b : Nat} (f : Float → Float → Float → Float → Float → Float) (g u : Array Float)
    (x : Fin a × Fin b) : (onGrid a b f g u).getD (x.1.val * b + x.2.val) 0 =
      f (g.getD (x.1.val * b + x.2.val) 0) (u.getD ((prev x.1).val * b + x.2.val) 0)
        (u.getD ((next x.1).val * b + x.2.val) 0) (u.getD (x.1.val * b + (prev x.2).val) 0)
        (u.getD (x.1.val * b + (next x.2).val) 0) := by
  have h := (place x.1 x.2).isLt
  have e1 := congrArg Fin.val (row_place x.1 x.2)
  have e2 := congrArg Fin.val (col_place x.1 x.2)
  simp only [row, col, place] at h e1 e2
  unfold onGrid
  rw [getD_ofFn _ _ h]
  dsimp only
  rw [e1, e2]
  rfl

theorem stored_next {a b : Nat} (r q : Float) (v u : Array Float) (k : Nat) (x : Fin a × Fin b) :
    stored r q v u (k+2) x = membraneCell r q (stored r q v u k x) (stored r q v u (k+1) (prev x.1, x.2))
      (stored r q v u (k+1) (next x.1, x.2)) (stored r q v u (k+1) (x.1, prev x.2))
      (stored r q v u (k+1) (x.1, next x.2)) := grid_get _ _ _ x

theorem stored_first {a b : Nat} (r q : Float) (v u : Array Float) (x : Fin a × Fin b) :
    stored r q v u 1 x = startCell r q (v.getD (x.1.val * b + x.2.val) 0) (stored r q v u 0 (prev x.1, x.2))
      (stored r q v u 0 (next x.1, x.2)) (stored r q v u 0 (x.1, prev x.2))
      (stored r q v u 0 (x.1, next x.2)) := grid_get _ _ _ x

theorem membrane_size {a b : Nat} (r q : Float) (v u : Array Float) (hu : u.size = a * b) :
    ∀ k, (membrane a b r q v u k).size = a * b ∧ (membrane a b r q v u (k+1)).size = a * b := by
  intro k
  induction k with
  | zero => exact ⟨hu, by simp [membrane, pair, onGrid]⟩
  | succ k ih => exact ⟨ih.2, by simp [membrane, pair, onGrid]⟩

/-! ### The equation -/

/-- A smooth solution of `u_tt = c₁² u_xx + c₂² u_yy`, periodic with lengths `Lx` and `Ly`. The functions `T1`, …, `Y4`
are its derivatives. The equation holds for all times, forward and backward. -/
structure MembraneSolution (c₁ c₂ Lx Ly : ℝ) (U T1 T2 T3 T4 X1 X2 X3 X4 Y1 Y2 Y3 Y4 : ℝ → ℝ → ℝ → ℝ)
    (A Bt Bt3 Bx2 Bx By2 By' : ℝ) : Prop where
  perx : ∀ t y x, U (x + Lx) y t = U x y t
  pery : ∀ t x y, U x (y + Ly) t = U x y t
  t1 : ∀ x y t, HasDerivAt (fun s => U x y s) (T1 x y t) t
  t2 : ∀ x y t, HasDerivAt (fun s => T1 x y s) (T2 x y t) t
  t3 : ∀ x y t, HasDerivAt (fun s => T2 x y s) (T3 x y t) t
  t4 : ∀ x y t, HasDerivAt (fun s => T3 x y s) (T4 x y t) t
  x1 : ∀ t y x, HasDerivAt (fun z => U z y t) (X1 x y t) x
  x2 : ∀ t y x, HasDerivAt (fun z => X1 z y t) (X2 x y t) x
  x3 : ∀ t y x, HasDerivAt (fun z => X2 z y t) (X3 x y t) x
  x4 : ∀ t y x, HasDerivAt (fun z => X3 z y t) (X4 x y t) x
  y1 : ∀ t x y, HasDerivAt (fun z => U x z t) (Y1 x y t) y
  y2 : ∀ t x y, HasDerivAt (fun z => Y1 x z t) (Y2 x y t) y
  y3 : ∀ t x y, HasDerivAt (fun z => Y2 x z t) (Y3 x y t) y
  y4 : ∀ t x y, HasDerivAt (fun z => Y3 x z t) (Y4 x y t) y
  size : ∀ x y t, |U x y t| ≤ A
  bt : ∀ x y t, |T4 x y t| ≤ Bt
  bt3 : ∀ x y, |T3 x y 0| ≤ Bt3
  bx2 : ∀ x y t, |X2 x y t| ≤ Bx2
  bx : ∀ x y t, |X4 x y t| ≤ Bx
  by2 : ∀ x y t, |Y2 x y t| ≤ By2
  bY : ∀ x y t, |Y4 x y t| ≤ By'
  eq : ∀ x y t, T2 x y t = c₁^2 * X2 x y t + c₂^2 * Y2 x y t

/-- Method error of one step. `r` and `q` are the stored `(c₁ dt / h₁)²` and `(c₂ dt / h₂)²`. -/
noncomputable def membraneDefect (c₁ c₂ dt h₁ h₂ r q Bt Bx2 Bx By2 By' : ℝ) : ℝ :=
  dt^4 * Bt/12 + r * h₁^4 * Bx/12 + q * h₂^4 * By'/12 + |(c₁ * dt)^2 - r * h₁^2| * Bx2 +
    |(c₂ * dt)^2 - q * h₂^2| * By2

section Defect
variable {c₁ c₂ Lx Ly : ℝ} {U T1 T2 T3 T4 X1 X2 X3 X4 Y1 Y2 Y3 Y4 : ℝ → ℝ → ℝ → ℝ}
  {A Bt Bt3 Bx2 Bx By2 By' : ℝ}

/-- The space part of a step, for the exact solution. -/
theorem space_part (sol : MembraneSolution c₁ c₂ Lx Ly U T1 T2 T3 T4 X1 X2 X3 X4 Y1 Y2 Y3 Y4 A Bt Bt3 Bx2 Bx
    By2 By') (x y t dt h₁ h₂ r q : ℝ) (h1 : 0 ≤ h₁) (h2 : 0 ≤ h₂) (r0 : 0 ≤ r) (q0 : 0 ≤ q) (rq : r + q = 1) :
    |r * (U (x - h₁) y t + U (x + h₁) y t) + q * (U x (y - h₂) t + U x (y + h₂) t) - 2 * U x y t -
      dt^2 * T2 x y t| ≤ r * h₁^4 * Bx/12 + q * h₂^4 * By'/12 + |(c₁ * dt)^2 - r * h₁^2| * Bx2 +
        |(c₂ * dt)^2 - q * h₂^2| * By2 := by
  have s1 := taylor_second (fun z => U z y t) _ _ _ _ x h₁ Bx h1 (sol.x1 t y) (sol.x2 t y) (sol.x3 t y)
    (sol.x4 t y) (fun z => sol.bx z y t)
  have s2 := taylor_second (fun z => U x z t) _ _ _ _ y h₂ By' h2 (sol.y1 t x) (sol.y2 t x) (sol.y3 t x)
    (sol.y4 t x) (fun z => sol.bY x z t)
  have w1 := mul_le_mul_of_nonneg_left s1 r0
  have w2 := mul_le_mul_of_nonneg_left s2 q0
  rw [← abs_of_nonneg r0, ← abs_mul, abs_of_nonneg r0] at w1
  rw [← abs_of_nonneg q0, ← abs_mul, abs_of_nonneg q0] at w2
  have m1 : |((c₁ * dt)^2 - r * h₁^2) * X2 x y t| ≤ |(c₁ * dt)^2 - r * h₁^2| * Bx2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (sol.bx2 x y t) (abs_nonneg _)
  have m2 : |((c₂ * dt)^2 - q * h₂^2) * Y2 x y t| ≤ |(c₂ * dt)^2 - q * h₂^2| * By2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (sol.by2 x y t) (abs_nonneg _)
  have key : r * (U (x - h₁) y t + U (x + h₁) y t) + q * (U x (y - h₂) t + U x (y + h₂) t) - 2 * U x y t -
      dt^2 * T2 x y t = r * (U (x + h₁) y t + U (x - h₁) y t - 2 * U x y t - h₁^2 * X2 x y t) +
        q * (U x (y + h₂) t + U x (y - h₂) t - 2 * U x y t - h₂^2 * Y2 x y t) -
        ((c₁ * dt)^2 - r * h₁^2) * X2 x y t - ((c₂ * dt)^2 - q * h₂^2) * Y2 x y t := by
    rw [sol.eq, show q = 1 - r by linarith]
    ring
  rw [key]
  have t1 := abs_sub (r * (U (x + h₁) y t + U (x - h₁) y t - 2 * U x y t - h₁^2 * X2 x y t) +
    q * (U x (y + h₂) t + U x (y - h₂) t - 2 * U x y t - h₂^2 * Y2 x y t) -
      ((c₁ * dt)^2 - r * h₁^2) * X2 x y t) (((c₂ * dt)^2 - q * h₂^2) * Y2 x y t)
  have t2 := abs_sub (r * (U (x + h₁) y t + U (x - h₁) y t - 2 * U x y t - h₁^2 * X2 x y t) +
    q * (U x (y + h₂) t + U x (y - h₂) t - 2 * U x y t - h₂^2 * Y2 x y t))
      (((c₁ * dt)^2 - r * h₁^2) * X2 x y t)
  have t3 := abs_add_le (r * (U (x + h₁) y t + U (x - h₁) y t - 2 * U x y t - h₁^2 * X2 x y t))
    (q * (U x (y + h₂) t + U x (y - h₂) t - 2 * U x y t - h₂^2 * Y2 x y t))
  linarith

theorem membrane_step (sol : MembraneSolution c₁ c₂ Lx Ly U T1 T2 T3 T4 X1 X2 X3 X4 Y1 Y2 Y3 Y4 A Bt Bt3 Bx2
    Bx By2 By') (x y t dt h₁ h₂ r q : ℝ) (hdt : 0 ≤ dt) (h1 : 0 ≤ h₁) (h2 : 0 ≤ h₂) (r0 : 0 ≤ r) (q0 : 0 ≤ q)
    (rq : r + q = 1) : |U x y (t + dt) - (r * (U (x - h₁) y t + U (x + h₁) y t) +
      q * (U x (y - h₂) t + U x (y + h₂) t) - U x y (t - dt))| ≤
        membraneDefect c₁ c₂ dt h₁ h₂ r q Bt Bx2 Bx By2 By' := by
  have s := space_part sol x y t dt h₁ h₂ r q h1 h2 r0 q0 rq
  have w := taylor_second (fun s => U x y s) _ _ _ _ t dt Bt hdt (sol.t1 x y) (sol.t2 x y) (sol.t3 x y)
    (sol.t4 x y) (fun s => sol.bt x y s)
  have key : U x y (t + dt) - (r * (U (x - h₁) y t + U (x + h₁) y t) +
      q * (U x (y - h₂) t + U x (y + h₂) t) - U x y (t - dt)) =
      (U x y (t + dt) + U x y (t - dt) - 2 * U x y t - dt^2 * T2 x y t) -
        (r * (U (x - h₁) y t + U (x + h₁) y t) + q * (U x (y - h₂) t + U x (y + h₂) t) - 2 * U x y t -
          dt^2 * T2 x y t) := by ring
  rw [key]
  unfold membraneDefect
  have t1 := abs_sub (U x y (t + dt) + U x y (t - dt) - 2 * U x y t - dt^2 * T2 x y t)
    (r * (U (x - h₁) y t + U (x + h₁) y t) + q * (U x (y - h₂) t + U x (y + h₂) t) - 2 * U x y t -
      dt^2 * T2 x y t)
  linarith

theorem membrane_start (sol : MembraneSolution c₁ c₂ Lx Ly U T1 T2 T3 T4 X1 X2 X3 X4 Y1 Y2 Y3 Y4 A Bt Bt3 Bx2
    Bx By2 By') (x y dt h₁ h₂ r q : ℝ) (hdt : 0 ≤ dt) (h1 : 0 ≤ h₁) (h2 : 0 ≤ h₂) (r0 : 0 ≤ r) (q0 : 0 ≤ q)
    (rq : r + q = 1) : |U x y dt - (1/2 * (r * (U (x - h₁) y 0 + U (x + h₁) y 0) +
      q * (U x (y - h₂) 0 + U x (y + h₂) 0)) + dt * T1 x y 0)| ≤
        dt^3 * Bt3/6 + membraneDefect c₁ c₂ dt h₁ h₂ r q Bt Bx2 Bx By2 By' / 2 := by
  have s := space_part sol x y 0 dt h₁ h₂ r q h1 h2 r0 q0 rq
  have w := FluxWitnessP9.taylor_four (fun s => U x y s) _ _ _ _ 0 dt Bt hdt (sol.t1 x y) (sol.t2 x y)
    (sol.t3 x y) (sol.t4 x y) (fun s => sol.bt x y s)
  simp only [zero_add] at w
  have m : |dt^3/6 * T3 x y 0| ≤ dt^3 * Bt3/6 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (sol.bt3 x y) (show 0 ≤ dt^3/6 by positivity)
    linarith
  unfold membraneDefect
  have w := abs_le.mp w
  have s := abs_le.mp s
  have m := abs_le.mp m
  rw [abs_le]
  constructor <;> linarith [w.1, w.2, s.1, s.2, m.1, m.2]
end Defect

/-- The program against any sequence `W` that nearly follows the scheme. `V` holds the exact `dt * velocity`. -/
theorem membrane_core {a b : Nat} (W : ℕ → Fin a × Fin b → ℝ) (V : Fin a × Fin b → ℝ) (r q : Float)
    (hr : Fin64 r) (hq : Fin64 q) (r0 : 0 ≤ dec r) (q0 : 0 ≤ dec q) (rq : dec r + dec q = 1)
    (v u : Array Float) (K : ℕ) (hK : K ≤ 2^24) (ε0 ω τ1 τ A E : ℝ) (hε : 0 ≤ ε0) (hω : 0 ≤ ω)
    (hτ1 : 0 ≤ τ1) (hτ : 0 ≤ τ) (size : ∀ k, k ≤ K → ∀ x, |W k x| ≤ A)
    (start : ∀ x : Fin a × Fin b, Fin64 (u.getD (x.1.val * b + x.2.val) 0) ∧
      |dec (u.getD (x.1.val * b + x.2.val) 0) - W 0 x| ≤ ε0)
    (velocity : ∀ x : Fin a × Fin b, Fin64 (v.getD (x.1.val * b + x.2.val) 0) ∧
      |dec (v.getD (x.1.val * b + x.2.val) 0)| ≤ A ∧ |dec (v.getD (x.1.val * b + x.2.val) 0) - V x| ≤ ω)
    (first : ∀ x : Fin a × Fin b, |W 1 x - (1/2 * (dec r * (W 0 (prev x.1, x.2) + W 0 (next x.1, x.2)) +
      dec q * (W 0 (x.1, prev x.2) + W 0 (x.1, next x.2))) + V x)| ≤ τ1)
    (step : ∀ (k : ℕ) (x : Fin a × Fin b), |W (k+2) x - (dec r * (W (k+1) (prev x.1, x.2) +
      W (k+1) (next x.1, x.2)) + dec q * (W (k+1) (x.1, prev x.2) + W (k+1) (x.1, next x.2)) - W k x)| ≤ τ)
    (hA : 1/2^100 ≤ A) (hAE : A + E ≤ 2^99)
    (hE : ε0 + K * (ε0 + (ε0 + ω + τ1)) + K * (K - 1) / 2 * τ ≤ E) :
    ∀ k, k ≤ K → ∀ x : Fin a × Fin b, Fin64 (stored r q v u k x) ∧
      |dec (stored r q v u k x) - W k x| ≤ E + 18 * K * (K+1) * (A + E) / 2^53 := by
  have r1 : |dec r| ≤ 1 := by rw [abs_of_nonneg r0]; linarith
  have q1 : |dec q| ≤ 1 := by rw [abs_of_nonneg q0]; linarith
  have cr (w : Fin a × Fin b → ℝ) (x : Fin a × Fin b) : cross (dec r) (dec q) (rows a b) (cols a b) w x =
      dec r * (w (next x.1, x.2) + w (prev x.1, x.2)) + dec q * (w (x.1, next x.2) + w (x.1, prev x.2)) := rfl
  exact leapfrog_error (cross (dec r) (dec q) (rows a b) (cols a b))
    (cross_tame _ _ r0 q0 rq _ _ (rows_cols a b)) (stored r q v u) W K 18 ε0 (ε0 + ω + τ1) τ A E (by norm_num)
    (by
      have k1 : (K:ℝ) ≤ 2^24 := by exact_mod_cast hK
      have k0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith) hε (by positivity) hτ hA hAE size start
    (fun _ M M0 M1 AM good x => by
      have R := start_rounding M0 M1 ⟨hr, r1⟩ ⟨hq, q1⟩ ⟨(velocity x).1, (velocity x).2.1.trans AM⟩
        (good (prev x.1, x.2)) (good (next x.1, x.2)) (good (x.1, prev x.2)) (good (x.1, next x.2))
      rw [stored_first]
      refine ⟨R.1, ?_⟩
      have t := first x
      have s1 := (start (prev x.1, x.2)).2
      have s2 := (start (next x.1, x.2)).2
      have s3 := (start (x.1, prev x.2)).2
      have s4 := (start (x.1, next x.2)).2
      have s5 := (velocity x).2.2
      have R2 := R.2
      change |dec (stored r q v u 0 (prev x.1, x.2)) - _| ≤ ε0 at s1
      change |dec (stored r q v u 0 (next x.1, x.2)) - _| ≤ ε0 at s2
      change |dec (stored r q v u 0 (x.1, prev x.2)) - _| ≤ ε0 at s3
      change |dec (stored r q v u 0 (x.1, next x.2)) - _| ≤ ε0 at s4
      generalize dec (startCell r q (v.getD (x.1.val * b + x.2.val) 0) (stored r q v u 0 (prev x.1, x.2))
        (stored r q v u 0 (next x.1, x.2)) (stored r q v u 0 (x.1, prev x.2))
        (stored r q v u 0 (x.1, next x.2))) = Z at R2 ⊢
      generalize dec (stored r q v u 0 (prev x.1, x.2)) = p1 at s1 R2
      generalize dec (stored r q v u 0 (next x.1, x.2)) = p2 at s2 R2
      generalize dec (stored r q v u 0 (x.1, prev x.2)) = p3 at s3 R2
      generalize dec (stored r q v u 0 (x.1, next x.2)) = p4 at s4 R2
      generalize dec (v.getD (x.1.val * b + x.2.val) 0) = p5 at s5 R2
      generalize W 0 (prev x.1, x.2) = u1 at s1 t
      generalize W 0 (next x.1, x.2) = u2 at s2 t
      generalize W 0 (x.1, prev x.2) = u3 at s3 t
      generalize W 0 (x.1, next x.2) = u4 at s4 t
      generalize V x = u5 at s5 t
      generalize W 1 x = Y at t ⊢
      have d1 : |dec r * ((p1 - u1) + (p2 - u2))| ≤ dec r * (2 * ε0) := by
        rw [abs_mul, abs_of_nonneg r0]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) r0
      have d2 : |dec q * ((p3 - u3) + (p4 - u4))| ≤ dec q * (2 * ε0) := by
        rw [abs_mul, abs_of_nonneg q0]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) q0
      have sum : dec r * (2 * ε0) + dec q * (2 * ε0) = 2 * ε0 := by rw [← add_mul, rq, one_mul]
      have key : Z - Y = (Z - (1/2 * (dec r * (p1 + p2) + dec q * (p3 + p4)) + p5)) +
          1/2 * (dec r * ((p1 - u1) + (p2 - u2))) + 1/2 * (dec q * ((p3 - u3) + (p4 - u4))) + (p5 - u5) -
          (Y - (1/2 * (dec r * (u1 + u2) + dec q * (u3 + u4)) + u5)) := by ring
      have d1 := abs_le.mp d1
      have d2 := abs_le.mp d2
      have s5 := abs_le.mp s5
      have R2 := abs_le.mp R2
      have t := abs_le.mp t
      rw [key, abs_le]
      constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, s5.1, s5.2, R2.1, R2.2, t.1, t.2])
    (fun k _ M M0 M1 g0 g1 x => by
      have R := membrane_rounding M0 M1 ⟨hr, r1⟩ ⟨hq, q1⟩ (g0 x) (g1 (prev x.1, x.2)) (g1 (next x.1, x.2))
        (g1 (x.1, prev x.2)) (g1 (x.1, next x.2))
      rw [stored_next]
      refine ⟨R.1, ?_⟩
      rw [cr]
      refine le_trans (le_of_eq ?_) R.2
      congr 1
      ring)
    (fun k _ x => by
      rw [cr]
      refine le_trans (le_of_eq ?_) (step k x)
      congr 1
      ring) hE

/-- **Total error of the two-dimensional wave solver.**

The grid has `a × b` cells and is periodic. The stored numbers `r` and `q` for `(c₁ dt / h₁)²` and `(c₂ dt / h₂)²` add up to
exactly 1, which is the largest stable timestep. After `k ≤ K` steps every value is finite and within
`E + 18 K (K+1) (A + E) / 2⁵³` of the exact solution, in every cell. -/
theorem membrane_error {a b : Nat} (ha : 0 < a) (hb : 0 < b) (c₁ c₂ Lx Ly dt : ℝ) (hLx : 0 < Lx)
    (hLy : 0 < Ly) (hdt : 0 ≤ dt) {U T1 T2 T3 T4 X1 X2 X3 X4 Y1 Y2 Y3 Y4 : ℝ → ℝ → ℝ → ℝ}
    {A Bt Bt3 Bx2 Bx By2 By' : ℝ} (sol : MembraneSolution c₁ c₂ Lx Ly U T1 T2 T3 T4 X1 X2 X3 X4 Y1 Y2 Y3 Y4 A
      Bt Bt3 Bx2 Bx By2 By') (r q : Float) (hr : Fin64 r) (hq : Fin64 q) (r0 : 0 ≤ dec r) (q0 : 0 ≤ dec q)
    (rq : dec r + dec q = 1) (v u : Array Float) (hu : u.size = a * b) (K : ℕ) (hK : K ≤ 2^24)
    (ε0 ω E : ℝ) (hε : 0 ≤ ε0) (hω : 0 ≤ ω)
    (start : ∀ x : Fin a × Fin b, Fin64 (u.getD (x.1.val * b + x.2.val) 0) ∧
      |dec (u.getD (x.1.val * b + x.2.val) 0) - U (cell (Lx/a) x.1) (cell (Ly/b) x.2) 0| ≤ ε0)
    (velocity : ∀ x : Fin a × Fin b, Fin64 (v.getD (x.1.val * b + x.2.val) 0) ∧
      |dec (v.getD (x.1.val * b + x.2.val) 0)| ≤ A ∧
      |dec (v.getD (x.1.val * b + x.2.val) 0) - dt * T1 (cell (Lx/a) x.1) (cell (Ly/b) x.2) 0| ≤ ω)
    (hA : 1/2^100 ≤ A) (hAE : A + E ≤ 2^99)
    (hE : ε0 + K * (ε0 + (ε0 + ω + dt^3 * Bt3/6 +
      membraneDefect c₁ c₂ dt (Lx/a) (Ly/b) (dec r) (dec q) Bt Bx2 Bx By2 By' / 2)) +
      K * (K - 1) / 2 * membraneDefect c₁ c₂ dt (Lx/a) (Ly/b) (dec r) (dec q) Bt Bx2 Bx By2 By' ≤ E) :
    ∀ k, k ≤ K → (membrane a b r q v u k).size = a * b ∧ ∀ x : Fin a × Fin b,
      Fin64 (stored r q v u k x) ∧
        |dec (stored r q v u k x) - U (cell (Lx/a) x.1) (cell (Ly/b) x.2) (k * dt)| ≤
          E + 18 * K * (K+1) * (A + E) / 2^53 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h1 : 0 ≤ Lx/a := by positivity
  have h2 : 0 ≤ Ly/b := by positivity
  have B1 := (abs_nonneg _).trans (sol.bt 0 0 0)
  have B2 := (abs_nonneg _).trans (sol.bt3 0 0)
  have B3 := (abs_nonneg _).trans (sol.bx2 0 0 0)
  have B4 := (abs_nonneg _).trans (sol.bx 0 0 0)
  have B5 := (abs_nonneg _).trans (sol.by2 0 0 0)
  have B6 := (abs_nonneg _).trans (sol.bY 0 0 0)
  have τ0 : 0 ≤ membraneDefect c₁ c₂ dt (Lx/a) (Ly/b) (dec r) (dec q) Bt Bx2 Bx By2 By' := by
    unfold membraneDefect
    positivity
  have nbr (x : Fin a × Fin b) (t : ℝ) :
      U (cell (Lx/a) (prev x.1)) (cell (Ly/b) x.2) t = U (cell (Lx/a) x.1 - Lx/a) (cell (Ly/b) x.2) t ∧
      U (cell (Lx/a) (next x.1)) (cell (Ly/b) x.2) t = U (cell (Lx/a) x.1 + Lx/a) (cell (Ly/b) x.2) t ∧
      U (cell (Lx/a) x.1) (cell (Ly/b) (prev x.2)) t = U (cell (Lx/a) x.1) (cell (Ly/b) x.2 - Ly/b) t ∧
      U (cell (Lx/a) x.1) (cell (Ly/b) (next x.2)) t = U (cell (Lx/a) x.1) (cell (Ly/b) x.2 + Ly/b) t :=
    ⟨prev_value' (fun z => U z (cell (Ly/b) x.2) t) Lx (fun z => sol.perx _ _ z) x.1,
      next_value (fun z => U z (cell (Ly/b) x.2) t) Lx (fun z => sol.perx _ _ z) x.1,
      prev_value' (fun z => U (cell (Lx/a) x.1) z t) Ly (fun z => sol.pery _ _ z) x.2,
      next_value (fun z => U (cell (Lx/a) x.1) z t) Ly (fun z => sol.pery _ _ z) x.2⟩
  have main := membrane_core (fun k x => U (cell (Lx/a) x.1) (cell (Ly/b) x.2) (k * dt))
    (fun x => dt * T1 (cell (Lx/a) x.1) (cell (Ly/b) x.2) 0) r q hr hq r0 q0 rq v u K hK ε0 ω
    (dt^3 * Bt3/6 + membraneDefect c₁ c₂ dt (Lx/a) (Ly/b) (dec r) (dec q) Bt Bx2 Bx By2 By' / 2)
    (membraneDefect c₁ c₂ dt (Lx/a) (Ly/b) (dec r) (dec q) Bt Bx2 Bx By2 By') A E hε hω (by positivity) τ0
    (fun k _ x => sol.size _ _ _)
    (fun x => by
      rw [Nat.cast_zero, zero_mul]
      exact start x) velocity
    (fun x => by
      have t := membrane_start sol (cell (Lx/a) x.1) (cell (Ly/b) x.2) dt (Lx/a) (Ly/b) (dec r) (dec q)
        hdt h1 h2 r0 q0 rq
      obtain ⟨n1, n2, n3, n4⟩ := nbr x 0
      dsimp only
      rw [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, n1, n2, n3, n4]
      exact t)
    (fun k x => by
      have t := membrane_step sol (cell (Lx/a) x.1) (cell (Ly/b) x.2) (((k+1 : ℕ):ℝ) * dt) dt (Lx/a) (Ly/b)
        (dec r) (dec q) hdt h1 h2 r0 q0 rq
      obtain ⟨n1, n2, n3, n4⟩ := nbr x (((k+1 : ℕ):ℝ) * dt)
      dsimp only
      rw [n1, n2, n3, n4, show ((k+2 : ℕ):ℝ) * dt = ((k+1 : ℕ):ℝ) * dt + dt by push_cast; ring]
      have e : (k:ℝ) * dt = ((k+1 : ℕ):ℝ) * dt - dt := by push_cast; ring
      rw [e]
      exact t) hA hAE (by
        refine le_trans (le_of_eq ?_) hE
        ring)
  intro k hk
  exact ⟨(membrane_size r q v u hu k).1, main k hk⟩

end FluxWitnessP9b
