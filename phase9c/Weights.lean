import Saddle

/-! A weight that is never negative, built from the four frequencies of the scheme. If the response were never negative, its sum against this
weight would not be negative either. -/
namespace FluxWitnessP9c
open FluxWitnessP9b Finset

/-- The cosine transform of the triangle is not negative. -/
theorem triangle (ε : ℝ) (m : ℤ) : 0 ≤ ∫ x in (0:ℝ)..ε, (ε-x) * Real.cos (m*x) := by
  by_cases hm : m = 0
  · subst hm
    have : ∫ x in (0:ℝ)..ε, (ε-x) * Real.cos (((0:ℤ):ℝ)*x) = ε^2/2 := by
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => ε*x - x^2/2)]
      · ring
      · intro x _
        have := ((hasDerivAt_id x).const_mul ε).fun_sub ((hasDerivAt_pow 2 x).div_const 2)
        refine this.congr_deriv ?_
        norm_num
      · exact (by fun_prop : Continuous fun x => ε - x).intervalIntegrable _ _
    rw [this]; positivity
  · have m0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    have : ∫ x in (0:ℝ)..ε, (ε-x) * Real.cos (m*x) = (1 - Real.cos (m*ε)) / m^2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (ε-x) * (Real.sin (m*x)/m) - Real.cos (m*x)/m^2)]
      · simp; ring
      · intro x _
        have h : HasDerivAt (fun x : ℝ => (m:ℝ)*x) m x := by simpa using (hasDerivAt_id x).const_mul (m:ℝ)
        have := (((hasDerivAt_id x).const_sub ε).fun_mul (h.sin.div_const (m:ℝ))).fun_sub (h.cos.div_const ((m:ℝ)^2))
        refine this.congr_deriv ?_
        simp only [id]; field_simp; ring
      · exact (by fun_prop : Continuous fun x => (ε - x) * Real.cos (m*x)).intervalIntegrable _ _
    rw [this]
    have := Real.cos_le_one (m*ε)
    exact div_nonneg (by linarith) (sq_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The transform near one of the four special points, averaged over the small square. -/
noncomputable def near (ε a b α β : ℝ) (k : ℕ) : ℝ :=
  square ε fun x y => (ε-x)*(ε-y) * wave (symbol a b (x+α) (y+β)) k

theorem cont_wave (a b α β ε : ℝ) (k : ℕ) : Cont fun x y => (ε-x)*(ε-y) * wave (symbol a b (x+α) (y+β)) k :=
  Continuous.mul (by fun_prop) ((wave_continuous k).comp (by unfold symbol; fun_prop))

theorem near_eq (a : ι → ℝ) {i j : ι} (hij : i ≠ j) (ε α β : ℝ) (hα : ∀ m : ℤ, Real.sin (m*α) = 0) (hβ : ∀ m : ℤ, Real.sin (m*β) = 0)
    (k : ℕ) : near ε (a i) (a j) α β k = ∑ z ∈ box k, gridPush a k z * (Real.cos (z i * α) * Real.cos (z j * β)) *
      ((∫ x in (0:ℝ)..ε, (ε-x) * Real.cos (z i * x)) * ∫ y in (0:ℝ)..ε, (ε-y) * Real.cos (z j * y)) := by
  have e : (fun x y => (ε-x)*(ε-y) * wave (symbol (a i) (a j) (x+α) (y+β)) k) = fun x y => ∑ z ∈ box k,
      gridPush a k z * (Real.cos (z i * α) * Real.cos (z j * β)) * (((ε-x) * Real.cos (z i * x)) * ((ε-y) * Real.cos (z j * y))) := by
    funext x y
    rw [← total_cos a hij, total_eq, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_add, mul_add, Real.cos_add, Real.cos_add, hα, hβ]; ring
  rw [near, e, square_sum _ _ fun z _ => by unfold Cont; fun_prop]
  exact sum_congr rfl fun z _ => by rw [square_mul, square_prod]

/-- **The weighted sum.** -/
theorem near_nonneg (a : ι → ℝ) {i j : ι} (hij : i ≠ j) (ε : ℝ) (k : ℕ) (pos : ∀ z, 0 ≤ gridPush a k z) {X Y Z : ℝ}
    (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (hZ : |Z| ≤ 1) :
    0 ≤ (1 + X*Y*Z) * near ε (a i) (a j) 0 0 k - (X + Y*Z) * near ε (a i) (a j) Real.pi 0 k -
      (Y + X*Z) * near ε (a i) (a j) 0 Real.pi k + (Z + X*Y) * near ε (a i) (a j) Real.pi Real.pi k := by
  have s0 (m : ℤ) : Real.sin (m*0) = 0 := by simp
  have sπ (m : ℤ) : Real.sin (m*Real.pi) = 0 := Real.sin_int_mul_pi m
  rw [near_eq a hij ε 0 0 s0 s0, near_eq a hij ε _ 0 sπ s0, near_eq a hij ε 0 _ s0 sπ, near_eq a hij ε _ _ sπ sπ]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_nonneg fun z _ => ?_
  have sq (m : ℤ) : Real.cos (m*Real.pi)^2 = 1 := by rw [Real.cos_sq', sπ]; norm_num
  have g1 := triangle ε (z i)
  have g2 := triangle ε (z j)
  set G := (∫ x in (0:ℝ)..ε, (ε-x) * Real.cos (z i * x)) * ∫ y in (0:ℝ)..ε, (ε-y) * Real.cos (z j * y)
  have G0 : 0 ≤ G := mul_nonneg g1 g2
  set s := Real.cos (z i * Real.pi)
  set t := Real.cos (z j * Real.pi)
  have hs : |s| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, one_pow]; exact sq (z i))
  have ht : |t| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, one_pow]; exact sq (z j))
  have b (u v : ℝ) (hu : |u| = 1) (hv : |v| ≤ 1) : -1 ≤ u*v ∧ u*v ≤ 1 := abs_le.mp (by rw [abs_mul, hu, one_mul]; exact hv)
  have f1 := b s X hs hX
  have f2 := b t Y ht hY
  have f3 := b (s*t) Z (by rw [abs_mul, hs, ht, one_mul]) hZ
  have key : 0 ≤ gridPush a k z * G * ((1 - s*X) * (1 - t*Y) * (1 + s*t*Z)) :=
    mul_nonneg (mul_nonneg (pos z) G0) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  refine le_trans key (le_of_eq ?_)
  have q1 := sq (z i)
  have q2 := sq (z j)
  simp only [mul_zero, Real.cos_zero, mul_one, one_mul]
  linear_combination (gridPush a k z * G) * ((- X*Z*t + X*Y*Z*t^2) * q1 + (- Y*Z*s + X*Y*Z) * q2)
end FluxWitnessP9c
