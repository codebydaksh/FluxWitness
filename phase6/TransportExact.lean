import ProgramRate

/-! The exact solution of the transport equation `u_t + a u_x = 0`, and how well one upwind step
follows it. -/

set_option autoImplicit false

namespace FluxWitnessP6
open Set

/-- The starting profile moved with speed `a`. -/
def moved (f : ℝ → ℝ) (a x t : ℝ) : ℝ := f (x - a * t)

/-- It solves the equation. -/
theorem moved_solves (f : ℝ → ℝ) (hf : Differentiable ℝ f) (a x t : ℝ) :
    deriv (fun s => moved f a x s) t + a * deriv (fun y => moved f a y t) x = 0 := by
  have h := (hf (x - a * t)).hasDerivAt
  have h1 : HasDerivAt (fun s => moved f a x s) (deriv f (x - a * t) * (-a)) t := by
    have g : HasDerivAt (fun s : ℝ => x - a * s) (-a) t := by
      have := ((hasDerivAt_id' t).const_mul a).const_sub x
      simpa using this
    exact h.comp t g
  have h2 : HasDerivAt (fun y => moved f a y t) (deriv f (x - a * t) * 1) x :=
    h.comp x ((hasDerivAt_id' x).sub_const (a * t))
  rw [h1.deriv, h2.deriv]
  ring

theorem moved_start (f : ℝ → ℝ) (a x : ℝ) : moved f a x 0 = f x := by simp [moved]

/-- **It is the only solution.** -/
theorem moved_unique (f : ℝ → ℝ) (a : ℝ) (U : ℝ × ℝ → ℝ) (hU : Differentiable ℝ U)
    (eq : ∀ x t, deriv (fun s => U (x, s)) t + a * deriv (fun y => U (y, t)) x = 0)
    (start : ∀ x, U (x, 0) = f x) (x t : ℝ) : U (x, t) = moved f a x t := by
  -- follow the solution along the line y = z + a s
  have along (z s : ℝ) : HasDerivAt (fun s => U (z + a * s, s)) 0 s := by
    have hF := (hU (z + a * s, s)).hasFDerivAt
    have line : HasDerivAt (fun s : ℝ => (z + a * s, s)) (a, (1:ℝ)) s := by
      have g : HasDerivAt (fun s : ℝ => z + a * s) a s := by
        have := ((hasDerivAt_id' s).const_mul a).const_add z
        simpa using this
      exact g.prodMk (hasDerivAt_id' s)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (z + a * s, s)) s hF line
    have hx : HasDerivAt (fun y => U (y, s)) (fderiv ℝ U (z + a * s, s) (1, 0)) (z + a * s) :=
      HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (y, s)) (z + a * s) hF ((hasDerivAt_id' (z + a * s)).prodMk (hasDerivAt_const _ s))
    have ht : HasDerivAt (fun r => U (z + a * s, r)) (fderiv ℝ U (z + a * s, s) (0, 1)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (z + a * s, r)) s hF ((hasDerivAt_const s (z + a * s)).prodMk (hasDerivAt_id' s))
    have e := eq (z + a * s) s
    rw [ht.deriv, hx.deriv] at e
    have split : fderiv ℝ U (z + a * s, s) (a, 1) =
        a * fderiv ℝ U (z + a * s, s) (1, 0) + fderiv ℝ U (z + a * s, s) (0, 1) := by
      have : ((a, 1) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + (0, 1) := by simp
      rw [this, map_add, map_smul, smul_eq_mul]
    refine h.congr_deriv ?_
    rw [split]
    linarith
  have const := is_const_of_deriv_eq_zero (f := fun s => U (x - a * t + a * s, s))
    (fun s => (along (x - a * t) s).differentiableAt) (fun s => (along (x - a * t) s).deriv) t 0
  simp only [sub_add_cancel, mul_zero, add_zero] at const
  rw [const, start]
  rfl

/-- `B y²/2 ± f` is convex when `|f''| ≤ B`. -/
theorem convex_of_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (B : ℝ)
    (hB : ∀ x, deriv (deriv f) x ≤ B) : ConvexOn ℝ univ fun y => B * y^2/2 - f y := by
  have d1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1) (f := f)).mp (by rw [one_add_one_eq_two]; exact hf)
    exact h.2.2
  have h1 (x : ℝ) : HasDerivAt (fun y => B * y^2/2 - f y) (B * x - deriv f x) x := by
    have g := (((hasDerivAt_pow 2 x).const_mul B).div_const 2).fun_sub
      (hf.differentiable (by norm_num) x).hasDerivAt
    exact g.congr_deriv (by norm_num; ring)
  have h2 (x : ℝ) : HasDerivAt (fun y => B * y - deriv f y) (B - deriv (deriv f) x) x := by
    have g := ((hasDerivAt_id' x).const_mul B).fun_sub
      (d1.differentiable (by norm_num) x).hasDerivAt
    exact g.congr_deriv (by ring)
  have e1 : deriv (fun y => B * y^2/2 - f y) = fun y => B * y - deriv f y :=
    funext fun x => (h1 x).deriv
  refine convexOn_univ_of_deriv2_nonneg (fun x => (h1 x).differentiableAt) ?_ fun x => ?_
  · rw [e1]
    exact fun x => (h2 x).differentiableAt
  · change 0 ≤ deriv (deriv fun y => B * y^2/2 - f y) x
    rw [e1, (h2 x).deriv]
    linarith [hB x]

/-- **Consistency of the upwind step**: linear interpolation between two cells. -/
theorem upwind_consistent (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (B : ℝ)
    (hB : ∀ x, |deriv (deriv f) x| ≤ B) (c h x : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    |(1 - c) * f x + c * f (x - h) - f (x - c * h)| ≤ c * (1 - c) * (h^2 * B/2) := by
  have half (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hb : ∀ x, deriv (deriv g) x ≤ B) :
      (1 - c) * g x + c * g (x - h) - g (x - c * h) ≤ c * (1 - c) * (h^2 * B/2) := by
    have cv := (convex_of_bound g hg B hb).2 (mem_univ x) (mem_univ (x - h))
      (sub_nonneg.mpr c1) c0 (by ring)
    simp only [smul_eq_mul] at cv
    have e : (1 - c) * x + c * (x - h) = x - c * h := by ring
    rw [e] at cv
    linarith
  have up := half f hf fun x => (abs_le.mp (hB x)).2
  have down := half (fun y => -f y) hf.neg fun x => by
    have e1 : (deriv fun y => -f y) = fun y => -deriv f y := by
      funext y
      exact deriv.fun_neg
    rw [e1, deriv.fun_neg]
    linarith [(abs_le.mp (hB x)).1]
  rw [abs_le]
  constructor
  · linarith
  · exact up

end FluxWitnessP6
