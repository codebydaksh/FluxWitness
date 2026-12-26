import LineEquation

/-! An exact solution for the line equation: a wave that moves, spreads and cools.

It shows that the conditions of `line_error` can be met, and covers heat with cooling (`a = 0`) and
transport with diffusion (`κ = 0`). -/

set_option autoImplicit false

namespace FluxWitnessP7
open Set

/-- `exp(-λ t) cos(k x - ω t)`. -/
noncomputable def wavePart (lam om k x t : ℝ) : ℝ := Real.exp (-lam * t) * Real.cos (k * x - om * t)

/-- The same with a sine. -/
noncomputable def sinePart (lam om k x t : ℝ) : ℝ := Real.exp (-lam * t) * Real.sin (k * x - om * t)

theorem wave_dx (lam om k x t : ℝ) :
    HasDerivAt (fun y => wavePart lam om k y t) (-k * sinePart lam om k x t) x := by
  have h := (((hasDerivAt_id' x).const_mul k).sub_const (om * t)).cos.const_mul (Real.exp (-lam * t))
  exact h.congr_deriv (by unfold sinePart; ring)

theorem sine_dx (lam om k x t : ℝ) :
    HasDerivAt (fun y => sinePart lam om k y t) (k * wavePart lam om k x t) x := by
  have h := (((hasDerivAt_id' x).const_mul k).sub_const (om * t)).sin.const_mul (Real.exp (-lam * t))
  exact h.congr_deriv (by unfold wavePart; ring)

theorem wave_dt (lam om k x t : ℝ) : HasDerivAt (fun s => wavePart lam om k x s)
    (-lam * wavePart lam om k x t + om * sinePart lam om k x t) t := by
  have h := ((hasDerivAt_id' t).const_mul (-lam)).exp.fun_mul
    (((hasDerivAt_id' t).const_mul om).const_sub (k * x)).cos
  exact h.congr_deriv (by unfold wavePart sinePart; ring)

theorem sine_dt (lam om k x t : ℝ) : HasDerivAt (fun s => sinePart lam om k x s)
    (-lam * sinePart lam om k x t - om * wavePart lam om k x t) t := by
  have h := ((hasDerivAt_id' t).const_mul (-lam)).exp.fun_mul
    (((hasDerivAt_id' t).const_mul om).const_sub (k * x)).sin
  exact h.congr_deriv (by unfold wavePart sinePart; ring)

theorem part_size (lam om k x t : ℝ) (h : 0 ≤ lam * t) :
    |wavePart lam om k x t| ≤ 1 ∧ |sinePart lam om k x t| ≤ 1 := by
  have e : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e0 := (Real.exp_pos (-lam * t)).le
  unfold wavePart sinePart
  rw [abs_mul, abs_mul, abs_of_nonneg e0]
  constructor
  · nlinarith [Real.abs_cos_le_one (k * x - om * t), abs_nonneg (Real.cos (k * x - om * t))]
  · nlinarith [Real.abs_sin_le_one (k * x - om * t), abs_nonneg (Real.sin (k * x - om * t))]

/-- **A moving, spreading and cooling wave satisfies every condition on the solution.** -/
theorem wave_solution (L T D ap am κ : ℝ) (m : Nat) (hL : 0 < L) (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (k lam om : ℝ) (hk : k = m * (2 * Real.pi) / L) (hlam : lam = D * k^2 + κ)
    (hom : om = (ap - am) * k) :
    LineSolution L T (fun _ _ => D) (fun _ _ => ap) (fun _ _ => am) (fun _ _ => κ) (fun _ _ => 0)
      (wavePart lam om k) (fun x t => -lam * wavePart lam om k x t + om * sinePart lam om k x t)
      (fun x t => (lam^2 - om^2) * wavePart lam om k x t - 2 * lam * om * sinePart lam om k x t)
      (fun x t => -k * sinePart lam om k x t) (fun x t => -k^2 * wavePart lam om k x t)
      (fun x t => k^3 * sinePart lam om k x t) (fun x t => k^4 * wavePart lam om k x t)
      1 (k^2) (k^4) ((lam + |om|)^2) := by
  have l0 : 0 ≤ lam := by rw [hlam]; positivity
  have sz (x t : ℝ) (ht : t ∈ Icc 0 T) := part_size lam om k x t (mul_nonneg l0 ht.1)
  refine ⟨fun t x => ?_, fun x t _ => wave_dt lam om k x t, fun x t _ => ?_,
    fun t _ x => wave_dx lam om k x t, fun t _ x => ?_, fun t _ x => ?_, fun t _ x => ?_,
    fun x t ht => (sz x t ht).1, fun x t ht => ?_, fun x t ht => ?_, fun x t ht => ?_, fun x t _ => ?_⟩
  · unfold wavePart
    have e : k * (x + L) - om * t = k * x - om * t + m * (2 * Real.pi) := by
      rw [hk]
      field_simp
      ring
    rw [e, Real.cos_add_nat_mul_two_pi]
  · exact (((wave_dt lam om k x t).const_mul (-lam)).fun_add
      ((sine_dt lam om k x t).const_mul om)).congr_deriv (by ring)
  · exact ((sine_dx lam om k x t).const_mul (-k)).congr_deriv (by ring)
  · exact ((wave_dx lam om k x t).const_mul (-k^2)).congr_deriv (by ring)
  · exact ((sine_dx lam om k x t).const_mul (k^3)).congr_deriv (by ring)
  · rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ k^2)]
    exact mul_le_of_le_one_right (by positivity) (sz x t ht).1
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k^4)]
    exact mul_le_of_le_one_right (by positivity) (sz x t ht).1
  · obtain ⟨h1, h2⟩ := sz x t ht
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * lam)]
    have a1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (lam^2 - om^2))
    have a2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * lam * |om|)
    have a3 : |lam^2 - om^2| ≤ lam^2 + om^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg lam, sq_nonneg om]
    have a4 : (lam + |om|)^2 = lam^2 + om^2 + 2 * lam * |om| := by
      rw [add_sq, sq_abs]
      ring
    rw [a4]
    linarith
  · rw [hlam, hom]
    ring

end FluxWitnessP7
