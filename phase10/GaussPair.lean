import Transform
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! Gaussian weights, and the response added up against them.

A Gaussian with a complex exponent is a superposition of waves, and the response added up against a wave is known. So the response added up
against a Gaussian is an integral over the frequencies. -/
namespace FluxWitnessP10
open FluxWitnessP9b FluxWitnessP9c Finset Complex MeasureTheory

/-- The weight of the frequency `t` in the Gaussian `exp (-c y²)`. -/
noncomputable def freq (c : ℂ) (t : ℝ) : ℂ := cexp (-(1/(4*c)) * (t:ℂ)^2)

theorem rate_re {c : ℂ} (hc : 0 < c.re) : 0 < (1/(4*c)).re := by
  have h : c ≠ 0 := fun h => by simp [h] at hc
  have : 0 < normSq c := normSq_pos.mpr h
  rw [show 1/(4*c) = (1/4:ℝ) * c⁻¹ by push_cast; field_simp, re_ofReal_mul, inv_re]
  positivity

/-- The size of the Gaussian that belongs to `freq c`. -/
noncomputable def size (c : ℂ) : ℂ := (Real.pi / (1/(4*c))) ^ (1/2:ℂ)

theorem size_ne {c : ℂ} (hc : 0 < c.re) : size c ≠ 0 := by
  have h : c ≠ 0 := fun h => by simp [h] at hc
  have pi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [size, Ne, cpow_eq_zero_iff]
  simp [h, Real.pi_ne_zero]

theorem freq_integrable {c : ℂ} (hc : 0 < c.re) : Integrable (freq c) :=
  integrable_cexp_neg_mul_sq (rate_re hc)

theorem gauss_wave {c : ℂ} (hc : 0 < c.re) (y : ℝ) : ∫ t : ℝ, freq c t * (Real.cos (y * t) : ℂ) = size c * cexp (-c * (y:ℂ)^2) := by
  have h0 : c ≠ 0 := fun h => by simp [h] at hc
  have f (s : ℂ) := fourierIntegral_gaussian (rate_re hc) s
  have i (s : ℂ) : Integrable fun t : ℝ => cexp (I * s * t) * cexp (-(1/(4*c)) * (t:ℂ)^2) := by
    have := integrable_cexp_quadratic (rate_re hc) (I*s) 0
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [← Complex.exp_add]; congr 1; ring
  have e : (fun t : ℝ => freq c t * (Real.cos (y*t) : ℂ)) = fun t : ℝ => (1/2:ℂ) * (cexp (I * y * t) * cexp (-(1/(4*c)) * (t:ℂ)^2)) +
      (1/2:ℂ) * (cexp (I * (-y) * t) * cexp (-(1/(4*c)) * (t:ℂ)^2)) := by
    funext t
    rw [freq, ofReal_cos, Complex.cos]; push_cast
    rw [show I * (y:ℂ) * t = y * t * I by ring, show I * (-(y:ℂ)) * t = -(y * t) * I by ring]; ring
  rw [e, integral_add ((i _).const_mul _) ((i _).const_mul _), integral_const_mul, integral_const_mul, f, f, size]
  rw [show -(y:ℂ)^2 / (4 * (1/(4*c))) = -c * (y:ℂ)^2 by field_simp, show -(-(y:ℂ))^2 / (4 * (1/(4*c))) = -c * (y:ℂ)^2 by field_simp]
  ring

/-- Turning a wave by half a period only changes signs. -/
theorem cos_shift (z : ℤ) (t : ℝ) {α : ℝ} (hα : α = 0 ∨ α = Real.pi) : Real.cos (z * (t + α)) = Real.cos (z * α) * Real.cos (z * t) := by
  have : Real.sin (z * α) = 0 := by rcases hα with h | h <;> simp [h, Real.sin_int_mul_pi]
  rw [mul_add, Real.cos_add, this]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The response after `k` steps, added up against a Gaussian in the directions `i` and `j`. The corner `(α, β)` gives the signs. -/
noncomputable def gsum (a : ι → ℝ) (i j : ι) (k : ℕ) (r s : ℝ) (c d : ℂ) (α β : ℝ) : ℂ :=
  ∑ x ∈ box k, (gridPush a k x : ℂ) * ((Real.cos (x i * α) * cexp (-c * ((x i / r : ℝ):ℂ)^2)) * (Real.cos (x j * β) * cexp (-d * ((x j / s : ℝ):ℂ)^2)))

theorem gsum_eq (a : ι → ℝ) {i j : ι} (hij : i ≠ j) (k : ℕ) (r s : ℝ) {c d : ℂ} (hc : 0 < c.re) (hd : 0 < d.re) {α β : ℝ}
    (hα : α = 0 ∨ α = Real.pi) (hβ : β = 0 ∨ β = Real.pi) : size c * size d * gsum a i j k r s c d α β =
      ∫ p : ℝ × ℝ, (freq c p.1 * freq d p.2) * (wave (symbol (a i) (a j) (p.1/r + α) (p.2/s + β)) k : ℂ) := by
  have one (x : ι → ℤ) : size c * size d * ((gridPush a k x : ℂ) * ((Real.cos (x i * α) * cexp (-c * ((x i / r : ℝ):ℂ)^2)) *
      (Real.cos (x j * β) * cexp (-d * ((x j / s : ℝ):ℂ)^2)))) =
      ∫ p : ℝ × ℝ, (gridPush a k x : ℂ) * ((freq c p.1 * (Real.cos (x i * (p.1/r + α)) : ℂ)) * (freq d p.2 * (Real.cos (x j * (p.2/s + β)) : ℂ))) := by
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul (fun t : ℝ => freq c t * (Real.cos (x i * (t/r + α)) : ℂ))
      (fun t : ℝ => freq d t * (Real.cos (x j * (t/s + β)) : ℂ))]
    have g {c : ℂ} (hc : 0 < c.re) (z : ℤ) (r : ℝ) {α : ℝ} (hα : α = 0 ∨ α = Real.pi) :
        ∫ t : ℝ, freq c t * (Real.cos (z * (t/r + α)) : ℂ) = Real.cos (z * α) * (size c * cexp (-c * ((z/r : ℝ):ℂ)^2)) := by
      rw [← gauss_wave hc, ← integral_const_mul]
      congr 1; funext t
      rw [cos_shift z _ hα, show (z:ℝ) * (t/r) = z/r * t by ring]; push_cast; ring
    rw [g hc _ _ hα, g hd _ _ hβ]; ring
  have cb {c : ℂ} (hc : 0 < c.re) (g : ℝ → ℝ) (hg : Continuous g) (z : ℤ) : Integrable fun t : ℝ => freq c t * (Real.cos (z * g t) : ℂ) := by
    refine (freq_integrable hc).mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Complex.norm_real]; exact Real.abs_cos_le_one _
  rw [gsum, mul_sum, sum_congr rfl fun x _ => one x, ← integral_finsetSum]
  · congr 1; funext p
    rw [← total_cos a hij k, total_eq]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  · intro x _
    refine Integrable.const_mul ?_ _
    exact (cb hc (fun t => t/r+α) (by fun_prop) (x i)).mul_prod (cb hd (fun t => t/s+β) (by fun_prop) (x j))
end FluxWitnessP10
