import WaveError

/-! A string that satisfies every condition of `wave_error` on the exact solution: a sine shape,
released at rest. -/

set_option autoImplicit false

namespace FluxWitnessP9

theorem sine_iterated (B κ : ℝ) (y : ℝ) :
    iteratedDeriv 2 (fun x => B * Real.sin (κ * x)) y = -(B * κ^2 * Real.sin (κ * y)) ∧
      iteratedDeriv 4 (fun x => B * Real.sin (κ * x)) y = B * κ^4 * Real.sin (κ * y) := by
  have lin (x : ℝ) : HasDerivAt (fun x => κ * x) κ x := by simpa using (hasDerivAt_id' x).const_mul κ
  have s (C x : ℝ) : HasDerivAt (fun x => C * Real.sin (κ * x)) (C * κ * Real.cos (κ * x)) x :=
    ((lin x).sin.const_mul C).congr_deriv (by ring)
  have k (C x : ℝ) : HasDerivAt (fun x => C * Real.cos (κ * x)) (-(C * κ) * Real.sin (κ * x)) x :=
    ((lin x).cos.const_mul C).congr_deriv (by ring)
  have d1 := funext fun x => (s B x).deriv
  have d2 := funext fun x => (k (B * κ) x).deriv
  have d3 := funext fun x => (s (-(B * κ * κ)) x).deriv
  have d4 := funext fun x => (k (-(B * κ * κ) * κ) x).deriv
  have i2 : iteratedDeriv 2 (fun x => B * Real.sin (κ * x)) =
      fun x => -(B * κ * κ) * Real.sin (κ * x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, d1, d2]
  refine ⟨by rw [i2]; ring, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_succ, i2, d3, d4]
  ring

/-- The conditions of the error theorem hold for `f x = B sin(j π x / L)` and velocity 0. -/
theorem sine_string (c B L : ℝ) (hc : 0 < c) (hL : 0 < L) (j : ℕ) :
    let κ := j * Real.pi / L
    let f := fun x => B * Real.sin (κ * x)
    Data c f (fun _ => 0) (|B| * κ^2) (|B| * κ^4) 0 0 0 ∧ OddAbout f 0 ∧ OddAbout f L ∧
      WaveSolution c f (fun _ => 0) (dalembert c f fun _ => 0) := by
  intro κ f
  have sm : ContDiff ℝ 4 f := contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have zero (n : ℕ) (y : ℝ) : |iteratedDeriv (n+1) (fun _ : ℝ => (0:ℝ)) y| ≤ c * 0 := by
    have : ∀ n, iteratedDeriv n (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
      intro n
      induction n with
      | zero => exact iteratedDeriv_zero
      | succ n ih => rw [iteratedDeriv_succ, ih, deriv_const']
    rw [this]
    simp
  have sine (y : ℝ) := Real.abs_sin_le_one (κ * y)
  refine ⟨⟨hc, sm, contDiff_const, fun y => ?_, fun y => ?_, zero 0, zero 1, zero 2⟩, fun y => ?_,
    fun y => ?_, wave_exists c hc f _ (sm.of_le (by norm_num)) contDiff_const⟩
  · rw [(sine_iterated B κ y).1, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg κ)]
    exact mul_le_of_le_one_right (by positivity) (sine y)
  · rw [(sine_iterated B κ y).2, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ^4)]
    exact mul_le_of_le_one_right (by positivity) (sine y)
  · simp only [f]
    rw [zero_add, zero_sub, mul_neg, Real.sin_neg]
    ring
  · simp only [f]
    have e : κ * L = j * Real.pi := by
      simp only [κ]
      field_simp
    rw [mul_add, mul_sub, e, Real.sin_add, Real.sin_sub, Real.sin_nat_mul_pi]
    ring

end FluxWitnessP9
