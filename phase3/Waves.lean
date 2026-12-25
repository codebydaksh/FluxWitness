import GeneralRun
import proofs.heat_final2

/-! Method error of the exact scheme for a finite sum of cosine waves.

The interval has length `L = n h`. Wave `m` is `cos(k y)` with `k L = m π`, for any whole number
`m`. Wave 0 is a constant. The scheme is linear, so the errors of the waves add. -/

set_option autoImplicit false

namespace FluxWitnessP3
open heat_1d.FiniteGrid heat_grid_bridge heat_reference heat_convergence

/-- Method error per unit of time for one wave of size 1: second order in `h` and in the timestep. -/
noncomputable def methodRate (D h k cap : ℝ) : ℝ :=
  D * h^2 * k^4/12 + (D^2 * h^2 * k^6/12) * cap + (D^3 * k^6/6) * cap^2

/-- Every whole-number wave satisfies the analytic conditions, including both reflecting ends. -/
theorem wave_conditions (n m : Nat) (D h k : ℝ) (dt : Nat → ℝ) (hD : 0 ≤ D)
    (ht : ∀ j, 0 ≤ dt j) (hk : k * ((n:ℝ) * h) = m * Real.pi) :
    ReferenceConditions n D h (k^4) (k^6) dt (fun x t => profile D k x t) := by
  have el := heat_final2.elapsed_nonneg dt ht
  constructor
  · intro j
    unfold profile
    fun_prop
  · intro x
    unfold profile
    fun_prop
  · intro j x
    simpa only [mul_zero, zero_sub] using even_extension D k x (elapsed dt j)
  · intro j x
    dsimp [profile]
    have angle : k * (2 * ((n:ℝ) * h) - x) = m * (2 * Real.pi) - k * x := by
      calc _ = 2 * (k * ((n:ℝ) * h)) - k * x := by ring
        _ = _ := by rw [hk]; ring
    rw [angle, Real.cos_nat_mul_two_pi_sub]
  · intro j x
    exact fourth_spatial_bound D k x (elapsed dt j) hD (el j)
  · intro j x
    exact sixth_spatial_bound D k x (elapsed dt j) hD (el j)
  · intro j x
    rw [(time_derivative D k x (elapsed dt j)).deriv]
    have hs := congrFun (space_iterated_even D k (elapsed dt j) 1) x
    change iteratedDeriv 2 (fun y => profile D k y (elapsed dt j)) x = _ at hs
    rw [hs]
    ring
  · intro j x
    rw [time_iterated]
    have hs := congrFun (space_iterated_even D k (elapsed dt j) 2) x
    change iteratedDeriv 4 (fun y => profile D k y (elapsed dt j)) x = _ at hs
    rw [hs]
    ring
  · intro j x s hs
    rw [Set.uIoo_of_le (le_add_of_nonneg_right (ht j))] at hs
    exact third_time_bound D k x s hD (le_trans (el j) hs.1.le)

/-- Method error of the exact scheme for one wave of size 1. -/
theorem wave_error {n : Nat} (m : Nat) (D h k cap : ℝ) (dt : Nat → ℝ) (hh : 0 < h) (hD : 0 ≤ D)
    (hk : k * ((n:ℝ) * h) = m * Real.pi) (hcap0 : 0 ≤ cap) (ht : ∀ j, 0 ≤ dt j)
    (hcap : ∀ j, dt j ≤ cap) (hCFL : ∀ j, 2 * D * dt j ≤ h * h) (K : Nat) (i : Fin n) :
    |evolve D h dt (fun j : Fin n => Real.cos (k * cell h j)) K i -
      profile D k (cell h i) (elapsed dt K)| ≤ methodRate D h k cap * elapsed dt K := by
  have h0 := exact_error_bound D h (k^4) (k^6) 0 cap (elapsed dt K) dt
    (fun x t => profile D k x t) (fun j : Fin n => Real.cos (k * cell h j)) hh hD (by positivity)
    (by positivity) hcap0 ht hcap hCFL (wave_conditions n m D h k dt hD ht hk)
    (by intro j; simp [initial_value]) K le_rfl i
  rw [zero_add] at h0
  exact h0

/-- One exact step is linear. -/
theorem heun_linear {n : Nat} (D dt h a : ℝ) (u v : Fin n → ℝ) :
    heat_1d.FiniteGrid.heun D dt h (fun i => a * u i + v i) =
      fun i => a * heat_1d.FiniteGrid.heun D dt h u i + heat_1d.FiniteGrid.heun D dt h v i := by
  funext i
  simp only [heat_1d.FiniteGrid.heun, heat_1d.FiniteGrid.euler, heat_1d.discreteSecondDeriv]
  ring

theorem evolve_linear {n : Nat} (D h a : ℝ) (dt : Nat → ℝ) (u v : Fin n → ℝ) (K : Nat) :
    evolve D h dt (fun i => a * u i + v i) K =
      fun i => a * evolve D h dt u K i + evolve D h dt v K i := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [evolve, ih]
    exact heun_linear _ _ _ _ _ _

theorem evolve_zero {n : Nat} (D h : ℝ) (dt : Nat → ℝ) (K : Nat) :
    evolve D h dt (fun _ : Fin n => (0:ℝ)) K = fun _ => 0 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [evolve, ih]
    funext i
    simp [heat_1d.FiniteGrid.heun, heat_1d.FiniteGrid.euler, heat_1d.discreteSecondDeriv]

/-- The exact scheme applied to a finite sum is the sum of the exact schemes. -/
theorem evolve_sum {n : Nat} (D h : ℝ) (dt : Nat → ℝ) (s : Finset Nat) (a : Nat → ℝ)
    (w : Nat → Fin n → ℝ) (K : Nat) :
    evolve D h dt (fun i => ∑ m ∈ s, a m * w m i) K =
      fun i => ∑ m ∈ s, a m * evolve D h dt (w m) K i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evolve_zero D h dt K
  | insert m s hm ih =>
    simp only [Finset.sum_insert hm]
    rw [evolve_linear D h (a m) dt (w m) (fun i => ∑ m ∈ s, a m * w m i) K, ih]

/-- The exact scheme does not enlarge an error in the starting values. -/
theorem evolve_start {n : Nat} (D h e : ℝ) (dt : Nat → ℝ) (u v : Fin n → ℝ) (hh : 0 < h)
    (hD : 0 ≤ D) (ht : ∀ j, 0 ≤ dt j) (hCFL : ∀ j, 2 * D * dt j ≤ h * h)
    (huv : ∀ i, |u i - v i| ≤ e) (K : Nat) (i : Fin n) :
    |evolve D h dt u K i - evolve D h dt v K i| ≤ e := by
  have main : Bounded (-e) e (fun i => evolve D h dt u K i - evolve D h dt v K i) := by
    induction K with
    | zero => exact fun i => abs_le.mp (huv i)
    | succ K ih => exact heun_difference_bounded D (dt K) h e _ _ hh hD (ht K) (hCFL K) ih
  exact abs_le.mpr (main i)

/-- **Method error for a finite sum of waves**, together with the error of the starting values. -/
theorem waves_method_error {n : Nat} (D h cap eps0 : ℝ) (dt : Nat → ℝ) (s : Finset Nat)
    (a k : Nat → ℝ) (u : Fin n → ℝ) (hh : 0 < h) (hD : 0 ≤ D)
    (hk : ∀ m ∈ s, k m * ((n:ℝ) * h) = m * Real.pi) (hcap0 : 0 ≤ cap) (ht : ∀ j, 0 ≤ dt j)
    (hcap : ∀ j, dt j ≤ cap) (hCFL : ∀ j, 2 * D * dt j ≤ h * h)
    (hinit : ∀ i, |u i - ∑ m ∈ s, a m * Real.cos (k m * cell h i)| ≤ eps0) (K : Nat) (i : Fin n) :
    |evolve D h dt u K i - ∑ m ∈ s, a m * profile D (k m) (cell h i) (elapsed dt K)| ≤
      eps0 + ∑ m ∈ s, |a m| * (methodRate D h (k m) cap * elapsed dt K) := by
  have h1 := evolve_start D h eps0 dt u
    (fun j => ∑ m ∈ s, a m * Real.cos (k m * cell h j)) hh hD ht hCFL hinit K i
  rw [evolve_sum D h dt s a (fun m (j : Fin n) => Real.cos (k m * cell h j)) K] at h1
  have h2 : |(∑ m ∈ s, a m * evolve D h dt (fun j : Fin n => Real.cos (k m * cell h j)) K i) -
      ∑ m ∈ s, a m * profile D (k m) (cell h i) (elapsed dt K)| ≤
      ∑ m ∈ s, |a m| * (methodRate D h (k m) cap * elapsed dt K) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (wave_error m D h (k m) cap dt hh hD (hk m hm) hcap0 ht hcap hCFL K i) (abs_nonneg _)
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end FluxWitnessP3
