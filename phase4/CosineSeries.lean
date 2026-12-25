import WaveSolution
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The exact solution for an infinite sum of cosine waves.

The only condition on the starting profile is `Σ |a_m| < ∞`. For `t > 0` the decay factors make all
derivatives converge, so the sum solves the heat equation term by term. -/

set_option autoImplicit false

namespace FluxWitnessP4
open heat_reference FluxWitnessP3

/-- `Σ a_m exp(-D k_m² t) cos(k_m x)` with `k_m = m π / L`, over all `m = 0, 1, 2, …`. -/
noncomputable def cosineSeries (a : Nat → ℝ) (D L x t : ℝ) : ℝ :=
  ∑' m, a m * profile D (waveK L m) x t

theorem profile_le_one (D k x t : ℝ) (h : 0 ≤ D * t) : |profile D k x t| ≤ 1 := by
  unfold profile
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have e : -D * k^2 * t = -(k^2 * (D * t)) := by ring
  exact mul_le_one₀ (by rw [e]; exact Real.exp_le_one_iff.mpr (by
    have := mul_nonneg (sq_nonneg k) h
    linarith)) (abs_nonneg _) (Real.abs_cos_le_one _)

theorem term_summable (a : Nat → ℝ) (ha : Summable fun m => |a m|) (D L x t : ℝ)
    (h : 0 ≤ D * t) : Summable fun m => a m * profile D (waveK L m) x t :=
  Summable.of_norm_bounded ha fun m => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (profile_le_one _ _ _ _ h)

/-- `y exp(-y) ≤ 1`, used to absorb `k²`. -/
theorem mul_exp_neg_le (y : ℝ) : y * Real.exp (-y) ≤ 1 := by
  have h := Real.add_one_le_exp y
  have h1 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-y)), Real.exp_nonneg (-y)]

/-- For `D t ≥ s > 0`, `k² exp(-D k² t) ≤ 1/s`, whatever `k` is. -/
theorem sq_mul_decay (D k t s : ℝ) (hs : 0 < s) (h : s ≤ D * t) :
    k^2 * Real.exp (-D * k^2 * t) ≤ 1/s := by
  have h1 : Real.exp (-D * k^2 * t) ≤ Real.exp (-(k^2 * s)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg k)]
  rw [le_div_iff₀ hs]
  have h2 := mul_exp_neg_le (k^2 * s)
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg k) hs.le)
  nlinarith

theorem time_term (D k x t s : ℝ) (hs : 0 < s) (h : s ≤ D * t) :
    |k^2 * profile D k x t| ≤ 1/s := by
  unfold profile
  rw [← mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    (sq_mul_decay D k t s hs h)

theorem slope_term (D k x t s : ℝ) (hs : 0 < s) (h : s ≤ D * t) :
    |spatialDerivative D k x t| ≤ 1 + 1/s := by
  unfold spatialDerivative
  have hE := Real.exp_pos (-D * k^2 * t)
  have h1 : Real.exp (-D * k^2 * t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg (sq_nonneg k) (hs.le.trans h)]
  have h2 := sq_mul_decay D k t s hs h
  have h3 : |k| ≤ 1 + k^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (k - 1), sq_nonneg (k + 1)]
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hE]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h3 hE.le]

/-- **Time derivative, term by term.** -/
theorem series_time (a : Nat → ℝ) (ha : Summable fun m => |a m|) (D L x t : ℝ) (hD : 0 < D)
    (ht : 0 < t) : HasDerivAt (fun r => cosineSeries a D L x r)
      (∑' m, a m * (-D * (waveK L m)^2 * profile D (waveK L m) x t)) t := by
  have hs : 0 < D * (t/2) := by positivity
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (t/2)) (y₀ := t)
    (u := fun m => |a m| * (D * (1/(D * (t/2))))) (ha.mul_right _) isOpen_Ioi
    isPreconnected_Ioi
    (fun m r _ => (time_derivative D (waveK L m) x r).const_mul (a m)) (fun m r hr => ?_)
    (Set.mem_Ioi.mpr (by linarith)) (term_summable a ha D L x t (by positivity))
    (Set.mem_Ioi.mpr (by linarith))
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := time_term D (waveK L m) x r (D * (t/2)) hs
    (mul_le_mul_of_nonneg_left (le_of_lt (Set.mem_Ioi.mp hr)) hD.le)
  rw [show -D * (waveK L m)^2 * profile D (waveK L m) x r =
    -D * ((waveK L m)^2 * profile D (waveK L m) x r) by ring, abs_mul, abs_neg, abs_of_pos hD]
  exact mul_le_mul_of_nonneg_left h hD.le

/-- **First space derivative, term by term.** -/
theorem series_slope (a : Nat → ℝ) (ha : Summable fun m => |a m|) (D L x t : ℝ) (hD : 0 < D)
    (ht : 0 < t) : HasDerivAt (fun y => cosineSeries a D L y t)
      (∑' m, a m * spatialDerivative D (waveK L m) x t) x := by
  have hs : 0 < D * t := by positivity
  refine hasDerivAt_tsum (u := fun m => |a m| * (1 + 1/(D * t))) (ha.mul_right _)
    (fun m y => (space_derivative D (waveK L m) y t).const_mul (a m)) (fun m y => ?_)
    (y₀ := x) (term_summable a ha D L x t hs.le) x
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (slope_term D _ y t _ hs le_rfl) (abs_nonneg _)

/-- **Second space derivative, term by term.** -/
theorem series_curvature (a : Nat → ℝ) (ha : Summable fun m => |a m|) (D L x t : ℝ) (hD : 0 < D)
    (ht : 0 < t) :
    HasDerivAt (fun y => ∑' m, a m * spatialDerivative D (waveK L m) y t)
      (∑' m, a m * (-(waveK L m)^2 * profile D (waveK L m) x t)) x := by
  have hs : 0 < D * t := by positivity
  refine hasDerivAt_tsum (u := fun m => |a m| * (1/(D * t))) (ha.mul_right _)
    (fun m y => (space_second_derivative D (waveK L m) y t).const_mul (a m)) (fun m y => ?_)
    (y₀ := x) ?_ x
  · rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [show -(waveK L m)^2 * profile D (waveK L m) y t =
      -((waveK L m)^2 * profile D (waveK L m) y t) by ring, abs_neg]
    exact time_term D _ y t _ hs le_rfl
  · refine Summable.of_norm_bounded (ha.mul_right (1 + 1/(D * t))) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (slope_term D _ x t _ hs le_rfl) (abs_nonneg _)

/-- **The series solves the heat equation** for every `t > 0`. -/
theorem cosineSeries_heat (a : Nat → ℝ) (ha : Summable fun m => |a m|) (D L x t : ℝ)
    (hD : 0 < D) (ht : 0 < t) :
    deriv (fun r => cosineSeries a D L x r) t =
      D * deriv (fun y => deriv (fun z => cosineSeries a D L z t) y) x := by
  rw [(series_time a ha D L x t hD ht).deriv,
    funext fun y => (series_slope a ha D L y t hD ht).deriv,
    (series_curvature a ha D L x t hD ht).deriv, ← tsum_mul_left]
  exact tsum_congr fun m => by ring

/-- It starts from the profile `Σ a_m cos(k_m x)`. -/
theorem cosineSeries_initial (a : Nat → ℝ) (D L x : ℝ) :
    cosineSeries a D L x 0 = ∑' m, a m * Real.cos (waveK L m * x) :=
  tsum_congr fun m => by rw [initial_value]

/-- It is continuous on all of `t ≥ 0`, so the starting profile is really attained. -/
theorem cosineSeries_continuous (a : Nat → ℝ) (ha : Summable fun m => |a m|) (D L : ℝ)
    (hD : 0 ≤ D) :
    ContinuousOn (fun p : ℝ × ℝ => cosineSeries a D L p.1 p.2) {p | 0 ≤ p.2} := by
  refine continuousOn_tsum (u := fun m => |a m|) (fun m => ?_) ha fun m p hp => ?_
  · unfold profile
    fun_prop
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (profile_le_one _ _ _ _ (mul_nonneg hD hp))

/-- Its slope is zero at both ends for every `t > 0`. -/
theorem cosineSeries_boundary (a : Nat → ℝ) (ha : Summable fun m => |a m|) (D L t : ℝ)
    (hD : 0 < D) (ht : 0 < t) (hL : L ≠ 0) :
    deriv (fun x => cosineSeries a D L x t) 0 = 0 ∧
      deriv (fun x => cosineSeries a D L x t) L = 0 := by
  rw [(series_slope a ha D L 0 t hD ht).deriv, (series_slope a ha D L L t hD ht).deriv]
  have e (m : Nat) : waveK L m * L = m * Real.pi := div_mul_cancel₀ _ hL
  constructor
  · simp [spatialDerivative]
  · simp [spatialDerivative, e, Real.sin_nat_mul_pi]

/-- A finite sum is the case where all but finitely many coefficients are zero. -/
theorem cosineSeries_finite (s : Finset Nat) (a : Nat → ℝ) (hs : ∀ m, m ∉ s → a m = 0)
    (D L x t : ℝ) : cosineSeries a D L x t = waveSolution s a D L x t :=
  tsum_eq_sum fun m hm => by rw [hs m hm, zero_mul]

end FluxWitnessP4
