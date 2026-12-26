import MembraneError

/-! Solutions that satisfy the conditions of `membrane_error`: standing waves with any wave numbers. -/

set_option autoImplicit false

namespace FluxWitnessP9b

/-- `B cos(κ x) cos(l y) cos(ν t)` with `ν² = c₁² κ² + c₂² l²` satisfies every condition on the exact solution. -/
theorem standing_wave (B c₁ c₂ Lx Ly κ l ν : ℝ) (hν : ν^2 = c₁^2 * κ^2 + c₂^2 * l^2) (m n : ℤ)
    (hκ : κ * Lx = m * (2 * Real.pi)) (hl : l * Ly = n * (2 * Real.pi)) :
    MembraneSolution c₁ c₂ Lx Ly
      (fun x y t => B * Real.cos (κ * x) * Real.cos (l * y) * Real.cos (ν * t))
      (fun x y t => -(B * Real.cos (κ * x) * Real.cos (l * y) * ν * Real.sin (ν * t)))
      (fun x y t => -(B * Real.cos (κ * x) * Real.cos (l * y) * ν^2 * Real.cos (ν * t)))
      (fun x y t => B * Real.cos (κ * x) * Real.cos (l * y) * ν^3 * Real.sin (ν * t))
      (fun x y t => B * Real.cos (κ * x) * Real.cos (l * y) * ν^4 * Real.cos (ν * t))
      (fun x y t => -(B * κ * Real.sin (κ * x) * Real.cos (l * y) * Real.cos (ν * t)))
      (fun x y t => -(B * κ^2 * Real.cos (κ * x) * Real.cos (l * y) * Real.cos (ν * t)))
      (fun x y t => B * κ^3 * Real.sin (κ * x) * Real.cos (l * y) * Real.cos (ν * t))
      (fun x y t => B * κ^4 * Real.cos (κ * x) * Real.cos (l * y) * Real.cos (ν * t))
      (fun x y t => -(B * l * Real.cos (κ * x) * Real.sin (l * y) * Real.cos (ν * t)))
      (fun x y t => -(B * l^2 * Real.cos (κ * x) * Real.cos (l * y) * Real.cos (ν * t)))
      (fun x y t => B * l^3 * Real.cos (κ * x) * Real.sin (l * y) * Real.cos (ν * t))
      (fun x y t => B * l^4 * Real.cos (κ * x) * Real.cos (l * y) * Real.cos (ν * t))
      |B| (|B| * ν^4) 0 (|B| * κ^2) (|B| * κ^4) (|B| * l^2) (|B| * l^4) := by
  have lin (r x : ℝ) : HasDerivAt (fun x => r * x) r x := by simpa using (hasDerivAt_id' x).const_mul r
  have c (C r x : ℝ) : HasDerivAt (fun x => C * Real.cos (r * x)) (-(C * r * Real.sin (r * x))) x :=
    ((lin r x).cos.const_mul C).congr_deriv (by ring)
  have s (C r x : ℝ) : HasDerivAt (fun x => C * Real.sin (r * x)) (C * r * Real.cos (r * x)) x :=
    ((lin r x).sin.const_mul C).congr_deriv (by ring)
  have three (p q r : ℝ) (C : ℝ) (hC : 0 ≤ C) (D : ℝ) (hD : |D| = |B| * C) (hp : |p| ≤ 1) (hq : |q| ≤ 1)
      (hr : |r| ≤ 1) : |D * (p * q * r)| ≤ |B| * C := by
    rw [abs_mul, hD, abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) (unit_mul (unit_mul hp (abs_nonneg _) hq) (abs_nonneg _) hr)
  have co (x : ℝ) := Real.abs_cos_le_one x
  have ab (C : ℝ) (hC : 0 ≤ C) : |B * C| = |B| * C := by rw [abs_mul, abs_of_nonneg hC]
  have abn (C : ℝ) (hC : 0 ≤ C) : |(-(B * C))| = |B| * C := by rw [abs_neg, ab C hC]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t y x
    rw [show κ * (x + Lx) = κ * x + m * (2 * Real.pi) by rw [← hκ]; ring, Real.cos_add_int_mul_two_pi]
  · intro t x y
    rw [show l * (y + Ly) = l * y + n * (2 * Real.pi) by rw [← hl]; ring, Real.cos_add_int_mul_two_pi]
  · exact fun x y t => (c (B * Real.cos (κ * x) * Real.cos (l * y)) ν t).congr_deriv (by ring)
  · exact fun x y t => ((s (-(B * Real.cos (κ * x) * Real.cos (l * y) * ν)) ν t).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · exact fun x y t => ((c (-(B * Real.cos (κ * x) * Real.cos (l * y) * ν^2)) ν t).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · exact fun x y t => (s (B * Real.cos (κ * x) * Real.cos (l * y) * ν^3) ν t).congr_deriv (by ring)
  · exact fun t y x => ((c (B * Real.cos (l * y) * Real.cos (ν * t)) κ x).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · exact fun t y x => ((s (-(B * κ * Real.cos (l * y) * Real.cos (ν * t))) κ x).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · exact fun t y x => ((c (-(B * κ^2 * Real.cos (l * y) * Real.cos (ν * t))) κ x).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · exact fun t y x => ((s (B * κ^3 * Real.cos (l * y) * Real.cos (ν * t)) κ x).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · exact fun t x y => ((c (B * Real.cos (κ * x) * Real.cos (ν * t)) l y).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · exact fun t x y => ((s (-(B * l * Real.cos (κ * x) * Real.cos (ν * t))) l y).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · exact fun t x y => ((c (-(B * l^2 * Real.cos (κ * x) * Real.cos (ν * t))) l y).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · exact fun t x y => ((s (B * l^3 * Real.cos (κ * x) * Real.cos (ν * t)) l y).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by ring)
  · intro x y t
    have h := three (Real.cos (κ * x)) (Real.cos (l * y)) (Real.cos (ν * t)) 1 zero_le_one (B * 1) (ab 1 zero_le_one)
      (co _) (co _) (co _)
    rw [mul_one] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (mul_one _)))
    congr 1
    ring
  · intro x y t
    refine le_trans (le_of_eq ?_) (three (Real.cos (κ * x)) (Real.cos (l * y)) (Real.cos (ν * t)) (ν^4) (by positivity)
      (B * ν^4) (ab _ (by positivity)) (co _) (co _) (co _))
    congr 1
    ring
  · intro x y
    simp
  · intro x y t
    refine le_trans (le_of_eq ?_) (three (Real.cos (κ * x)) (Real.cos (l * y)) (Real.cos (ν * t)) (κ^2) (by positivity)
      (-(B * κ^2)) (abn _ (by positivity)) (co _) (co _) (co _))
    congr 1
    ring
  · intro x y t
    refine le_trans (le_of_eq ?_) (three (Real.cos (κ * x)) (Real.cos (l * y)) (Real.cos (ν * t)) (κ^4) (by positivity)
      (B * κ^4) (ab _ (by positivity)) (co _) (co _) (co _))
    congr 1
    ring
  · intro x y t
    refine le_trans (le_of_eq ?_) (three (Real.cos (κ * x)) (Real.cos (l * y)) (Real.cos (ν * t)) (l^2) (by positivity)
      (-(B * l^2)) (abn _ (by positivity)) (co _) (co _) (co _))
    congr 1
    ring
  · intro x y t
    refine le_trans (le_of_eq ?_) (three (Real.cos (κ * x)) (Real.cos (l * y)) (Real.cos (ν * t)) (l^4) (by positivity)
      (B * l^4) (ab _ (by positivity)) (co _) (co _) (co _))
    congr 1
    ring
  · intro x y t
    rw [hν]
    ring

end FluxWitnessP9b
