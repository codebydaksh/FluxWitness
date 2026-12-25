import proofs.heat_reference

/-! The exact solution for a finite sum of cosine waves on an interval of length `L` with
insulated ends. -/

set_option autoImplicit false

namespace FluxWitnessP3
open heat_reference

/-- Wave number of wave `m`. -/
noncomputable def waveK (L : ℝ) (m : Nat) : ℝ := m * Real.pi / L

/-- `∑ a_m exp(-D k_m² t) cos(k_m x)` with `k_m = m π / L`. Wave 0 is a constant. -/
noncomputable def waveSolution (s : Finset Nat) (a : Nat → ℝ) (D L x t : ℝ) : ℝ :=
  ∑ m ∈ s, a m * profile D (waveK L m) x t

/-- It solves `u_t = D u_xx`. -/
theorem waveSolution_heat (s : Finset Nat) (a : Nat → ℝ) (D L x t : ℝ) :
    deriv (fun r => waveSolution s a D L x r) t =
      D * deriv (fun y => deriv (fun z => waveSolution s a D L z t) y) x := by
  unfold waveSolution
  have h1 := (HasDerivAt.fun_sum fun m (_ : m ∈ s) =>
    (time_derivative D (waveK L m) x t).const_mul (a m)).deriv
  have h2 (y : ℝ) := (HasDerivAt.fun_sum fun m (_ : m ∈ s) =>
    (space_derivative D (waveK L m) y t).const_mul (a m)).deriv
  have h3 := (HasDerivAt.fun_sum fun m (_ : m ∈ s) =>
    (space_second_derivative D (waveK L m) x t).const_mul (a m)).deriv
  rw [h1, funext h2, h3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- It starts from the sum of cosines. -/
theorem waveSolution_initial (s : Finset Nat) (a : Nat → ℝ) (D L x : ℝ) :
    waveSolution s a D L x 0 = ∑ m ∈ s, a m * Real.cos (waveK L m * x) := by
  unfold waveSolution
  exact Finset.sum_congr rfl fun m _ => by rw [initial_value]

/-- Its slope is zero at both ends. -/
theorem waveSolution_boundary (s : Finset Nat) (a : Nat → ℝ) (D L t : ℝ) (hL : L ≠ 0) :
    deriv (fun x => waveSolution s a D L x t) 0 = 0 ∧
      deriv (fun x => waveSolution s a D L x t) L = 0 := by
  have h (y : ℝ) : deriv (fun z => waveSolution s a D L z t) y =
      ∑ m ∈ s, a m * spatialDerivative D (waveK L m) y t :=
    (HasDerivAt.fun_sum fun m (_ : m ∈ s) =>
      (space_derivative D (waveK L m) y t).const_mul (a m)).deriv
  rw [h, h]
  constructor
  · exact Finset.sum_eq_zero fun m _ => by simp [spatialDerivative]
  · refine Finset.sum_eq_zero fun m _ => ?_
    have e : waveK L m * L = m * Real.pi := div_mul_cancel₀ _ hL
    simp [spatialDerivative, e, Real.sin_nat_mul_pi]

/-- Changing diffusivity and time changes one wave by at most `k² |D t - D' t'|`. -/
theorem profile_shift (D D' k x t t' : ℝ) (h : 0 ≤ D * t) (h' : 0 ≤ D' * t') :
    |profile D k x t - profile D' k x t'| ≤ k^2 * |D * t - D' * t'| := by
  have ordered (p r : ℝ) (hr : 0 ≤ r) (hrp : r ≤ p) :
      |Real.exp (-p) - Real.exp (-r)| ≤ |p - r| := by
    have h1 : Real.exp (-p) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 := Real.add_one_le_exp (r - p)
    have h4 : Real.exp (-p) = Real.exp (-r) * Real.exp (r - p) := by
      rw [← Real.exp_add]
      ring_nf
    have h5 := Real.exp_nonneg (-r)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hrp)]
  have any (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) :
      |Real.exp (-p) - Real.exp (-r)| ≤ |p - r| := by
    rcases le_total r p with hle | hle
    · exact ordered p r hr hle
    · rw [abs_sub_comm, abs_sub_comm p r]
      exact ordered r p hp hle
  unfold profile
  rw [← sub_mul, abs_mul]
  have e1 : -D * k^2 * t = -(k^2 * (D * t)) := by ring
  have e2 : -D' * k^2 * t' = -(k^2 * (D' * t')) := by ring
  rw [e1, e2]
  have h1 := any (k^2 * (D * t)) (k^2 * (D' * t')) (by positivity) (by positivity)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg k)] at h1
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1

end FluxWitnessP3
