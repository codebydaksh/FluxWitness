import Taylor
import SmoothProfile
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The exact solution of the wave equation: d'Alembert's formula, and uniqueness. -/

set_option autoImplicit false

namespace FluxWitnessP9
open Set

/-- `u x t` solves `u_tt = c² u_xx` on the whole line, with starting shape `f` and starting velocity
`g`. It is twice continuously differentiable. The equation holds for all times, forward and backward. -/
structure WaveSolution (c : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2)
  wave : ∀ x t, deriv (fun s => deriv (fun r => u x r) s) t =
    c^2 * deriv (fun y => deriv (fun z => u z t) y) x
  start : ∀ x, u x 0 = f x
  velocity : ∀ x, deriv (fun r => u x r) 0 = g x

section Unique
variable {c : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- Slope along a straight path. -/
theorem along (h : WaveSolution c f g u) (a b p q s : ℝ) :
    HasDerivAt (fun s => u (a + p * s) (b + q * s))
      (fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2) (a + p * s, b + q * s) (p, q)) s := by
  have d := (h.smooth.differentiable (by norm_num) (a + p * s, b + q * s)).hasFDerivAt
  have path : HasDerivAt (fun s : ℝ => ((a + p * s, b + q * s) : ℝ × ℝ)) (p, q) s := by
    have h1 := ((hasDerivAt_id' s).const_mul p).const_add a
    have h2 := ((hasDerivAt_id' s).const_mul q).const_add b
    exact (h1.prodMk h2).congr_deriv (by simp)
  exact d.comp_hasDerivAt s path

/-- The same for the first derivatives. -/
theorem along_slope (h : WaveSolution c f g u) (a b p q : ℝ) (w : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2) (a + p * s, b + q * s) w)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2)) (a + p * s, b + q * s) (p, q) w) s := by
  have c1 : ContDiff ℝ 1 (fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2)) :=
    h.smooth.fderiv_right (by norm_num)
  have d := (c1.differentiable (by norm_num) (a + p * s, b + q * s)).hasFDerivAt
  have path : HasDerivAt (fun s : ℝ => ((a + p * s, b + q * s) : ℝ × ℝ)) (p, q) s := by
    have h1 := ((hasDerivAt_id' s).const_mul p).const_add a
    have h2 := ((hasDerivAt_id' s).const_mul q).const_add b
    exact (h1.prodMk h2).congr_deriv (by simp)
  have h1 := d.comp_hasDerivAt s path
  exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt (x := _)).comp_hasDerivAt s h1

theorem time_slope (h : WaveSolution c f g u) (x t : ℝ) : deriv (fun r => u x r) t =
    fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2) (x, t) (0, 1) := by
  have := (along h x 0 0 1 t).deriv
  simpa using this

theorem space_slope (h : WaveSolution c f g u) (x t : ℝ) : deriv (fun z => u z t) x =
    fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2) (x, t) (1, 0) := by
  have := (along h 0 t 1 0 x).deriv
  simpa using this

/-- The combination `c u_x + u_t` does not change along the lines `x + c t = const`. -/
theorem carried (h : WaveSolution c f g u) (x t : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2) (x, t) (c, 1) = c * deriv f (x + c * t) + g (x + c * t) := by
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ (fun p : ℝ × ℝ => u p.1 p.2) := ⟨_, rfl⟩
  have pde (p : ℝ × ℝ) : fderiv ℝ D p (0, 1) (0, 1) = c^2 * fderiv ℝ D p (1, 0) (1, 0) := by
    have h1 := h.wave p.1 p.2
    simp only [time_slope h, space_slope h] at h1
    have e1 := (along_slope h p.1 0 0 1 (0, 1) p.2).deriv
    have e2 := (along_slope h 0 p.2 1 0 (1, 0) p.1).deriv
    simp only [zero_mul, add_zero, one_mul, zero_add] at e1 e2
    rw [e1, e2] at h1
    rw [hD]
    exact h1
  have symm (p : ℝ × ℝ) : fderiv ℝ D p (1, 0) (0, 1) = fderiv ℝ D p (0, 1) (1, 0) := by
    rw [hD]
    exact (h.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have flat (s : ℝ) : HasDerivAt (fun s => D ((x + c * t) + (-c) * s, 0 + 1 * s) (c, 1)) 0 s := by
    have d := along_slope h (x + c * t) 0 (-c) 1 (c, 1) s
    rw [← hD] at d
    refine d.congr_deriv ?_
    have e1 : ((-c, 1) : ℝ × ℝ) = (-c) • ((1, 0) : ℝ × ℝ) + (0, 1) := by simp
    have e2 : ((c, 1) : ℝ × ℝ) = c • ((1, 0) : ℝ × ℝ) + (0, 1) := by simp
    rw [e1, e2]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    rw [pde, symm]
    ring
  have const := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt)
    (fun s => (flat s).deriv) t 0
  rw [show x + c * t + -c * t = x by ring, show x + c * t + -c * 0 = x + c * t by ring, zero_add,
    one_mul, mul_zero, zero_add] at const
  rw [← hD, const, show ((c, 1) : ℝ × ℝ) = c • ((1, 0) : ℝ × ℝ) + (0, 1) by simp, map_add, map_smul,
    smul_eq_mul, hD, ← space_slope h, ← time_slope h, h.velocity]
  simp only [h.start]

/-- **Uniqueness.** Two solutions with the same starting shape and velocity are equal. -/
theorem wave_unique {v : ℝ → ℝ → ℝ} (hu : WaveSolution c f g u) (hv : WaveSolution c f g v)
    (x t : ℝ) : u x t = v x t := by
  have flat (s : ℝ) : HasDerivAt (fun s => u ((x - c * t) + c * s) (0 + 1 * s) -
      v ((x - c * t) + c * s) (0 + 1 * s)) 0 s := by
    refine ((along hu (x - c * t) 0 c 1 s).fun_sub (along hv (x - c * t) 0 c 1 s)).congr_deriv ?_
    rw [carried hu, carried hv, sub_self]
  have const := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt)
    (fun s => (flat s).deriv) t 0
  rw [show x - c * t + c * t = x by ring, show x - c * t + c * 0 = x - c * t by ring,
    show (0:ℝ) + 1 * t = t by ring, show (0:ℝ) + 1 * 0 = 0 by ring, hu.start, hv.start, sub_self] at const
  linarith

end Unique

/-! ### D'Alembert's formula -/

/-- `(f(x - ct) + f(x + ct))/2 + 1/(2c) ∫ g` from `x - ct` to `x + ct`. -/
noncomputable def dalembert (c : ℝ) (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (f (x - c * t) + f (x + c * t)) / 2 + (∫ y in (x - c * t)..(x + c * t), g y) / (2 * c)

/-- The part that moves left, `σ = 1`, or right, `σ = -1`. -/
noncomputable def half (c σ : ℝ) (f g : ℝ → ℝ) (y : ℝ) : ℝ := (f y + σ * ((∫ z in 0..y, g z) / c)) / 2

theorem half_deriv (c σ : ℝ) (f f1 g : ℝ → ℝ) (hg : Continuous g) (y : ℝ) (hf : HasDerivAt f (f1 y) y) :
    HasDerivAt (half c σ f g) ((f1 y + σ * (g y / c)) / 2) y :=
  ((hf.fun_add (((hg.integral_hasStrictDerivAt 0 y).hasDerivAt.div_const c).const_mul σ)).div_const 2)

theorem dalembert_halves (c : ℝ) (f g : ℝ → ℝ) (hg : Continuous g) (x t : ℝ) :
    dalembert c f g x t = half c 1 f g (x + c * t) + half c (-1) f g (x - c * t) := by
  have e : (∫ y in (x - c * t)..(x + c * t), g y) =
      (∫ y in 0..(x + c * t), g y) - ∫ y in 0..(x - c * t), g y :=
    (intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)).symm
  unfold dalembert half
  rw [e]
  ring

theorem half_smooth (c σ : ℝ) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 2 (half c σ f g) := by
  have hI : ContDiff ℝ 2 (fun y => ∫ z in 0..y, g z) := by
    have d (y : ℝ) := (hg.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
    have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := fun y => ∫ z in 0..y, g z)).mpr
      ⟨fun y => (d y).differentiableAt, by simp, by
        rw [funext fun y => (d y).deriv]
        exact hg⟩
    rwa [one_add_one_eq_two] at h
  unfold half
  exact (hf.add (contDiff_const.mul (hI.div_const c))).div_const 2

/-- **Existence.** For a `C²` shape and a `C¹` velocity, d'Alembert's formula is a solution. -/
theorem wave_exists (c : ℝ) (hc : 0 < c) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    WaveSolution c f g (dalembert c f g) := by
  have f1 (y : ℝ) : HasDerivAt f (deriv f y) y := (hf.differentiable (by norm_num) y).hasDerivAt
  have cf1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := f)).mp
      (by rw [one_add_one_eq_two]; exact hf)
    exact h.2.2
  have f2 (y : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) y) y :=
    (cf1.differentiable (by norm_num) y).hasDerivAt
  have g1 (y : ℝ) : HasDerivAt g (deriv g y) y := (hg.differentiable (by norm_num) y).hasDerivAt
  have gc := hg.continuous
  have e : dalembert c f g = fun x t => half c 1 f g (x + c * t) + half c (-1) f g (x - c * t) := by
    funext x t
    exact dalembert_halves c f g gc x t
  have hh1 (σ y : ℝ) := half_deriv c σ f (deriv f) g gc y (f1 y)
  have hh2 (σ y : ℝ) : HasDerivAt (fun y => (deriv f y + σ * (g y / c)) / 2)
      ((deriv (deriv f) y + σ * (deriv g y / c)) / 2) y :=
    ((f2 y).fun_add (((g1 y).div_const c).const_mul σ)).div_const 2
  have pt (x s : ℝ) : HasDerivAt (fun s => x + c * s) c s :=
    (((hasDerivAt_id' s).const_mul c).const_add x).congr_deriv (by ring)
  have mt (x s : ℝ) : HasDerivAt (fun s => x - c * s) (-c) s :=
    (((hasDerivAt_id' s).const_mul c).const_sub x).congr_deriv (by ring)
  have px (t y : ℝ) : HasDerivAt (fun y => y + c * t) 1 y := (hasDerivAt_id' y).add_const _
  have mx (t y : ℝ) : HasDerivAt (fun y => y - c * t) 1 y := (hasDerivAt_id' y).sub_const _
  have dt (x s : ℝ) := ((hh1 1 (x + c * s)).comp s (pt x s)).fun_add
    ((hh1 (-1) (x - c * s)).comp s (mt x s))
  have dtt (x s : ℝ) := (((hh2 1 (x + c * s)).comp s (pt x s)).mul_const c).fun_add
    (((hh2 (-1) (x - c * s)).comp s (mt x s)).mul_const (-c))
  have dx (t y : ℝ) := ((hh1 1 (y + c * t)).comp y (px t y)).fun_add
    ((hh1 (-1) (y - c * t)).comp y (mx t y))
  have dxx (t y : ℝ) := (((hh2 1 (y + c * t)).comp y (px t y)).mul_const 1).fun_add
    (((hh2 (-1) (y - c * t)).comp y (mx t y)).mul_const 1)
  rw [e]
  refine ⟨?_, fun x t => ?_, fun x => ?_, fun x => ?_⟩
  · exact ((half_smooth c 1 f g hf hg).comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))).add
      ((half_smooth c (-1) f g hf hg).comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd)))
  · have a1 : (fun s => deriv (fun r => half c 1 f g (x + c * r) + half c (-1) f g (x - c * r)) s) =
        _ := funext fun s => (dt x s).deriv
    have a2 : (fun y => deriv (fun z => half c 1 f g (z + c * t) + half c (-1) f g (z - c * t)) y) =
        _ := funext fun y => (dx t y).deriv
    rw [a1, a2]
    refine (dtt x t).deriv.trans ?_
    refine Eq.trans ?_ (congrArg (fun z => c^2 * z) (dxx t x).deriv.symm)
    ring
  · simp only [mul_zero, add_zero, sub_zero]
    unfold half
    ring
  · refine (dt x 0).deriv.trans ?_
    simp only [mul_zero, add_zero, sub_zero]
    field_simp
    ring

/-- Every solution is given by d'Alembert's formula. -/
theorem wave_is_dalembert (c : ℝ) (hc : 0 < c) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (u : ℝ → ℝ → ℝ) (hu : WaveSolution c f g u) (x t : ℝ) :
    u x t = dalembert c f g x t := wave_unique hu (wave_exists c hc f g hf hg) x t

/-- `f` is odd about the point `p`. Data on `[0, L]` for a string with fixed ends are extended to
the whole line in this way, about both ends. -/
def OddAbout (f : ℝ → ℝ) (p : ℝ) : Prop := ∀ y, f (p + y) = -f (p - y)

/-- **Fixed ends.** If shape and velocity are odd about `p`, the solution is zero at `p` at all times. -/
theorem fixed_end (c : ℝ) (hc : 0 < c) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (u : ℝ → ℝ → ℝ) (hu : WaveSolution c f g u) (p : ℝ) (fp : OddAbout f p) (gp : OddAbout g p)
    (t : ℝ) : u p t = 0 := by
  rw [wave_is_dalembert c hc f g hf hg u hu]
  have h := intervalIntegral.integral_comp_sub_left (a := p - c * t) (b := p + c * t) g (2 * p)
  have e : (fun y => g (2 * p - y)) = fun y => -g y := by
    funext y
    have := gp (p - y)
    rw [show p + (p - y) = 2 * p - y by ring, show p - (p - y) = y by ring] at this
    exact this
  rw [e, intervalIntegral.integral_neg, show 2 * p - (p + c * t) = p - c * t by ring,
    show 2 * p - (p - c * t) = p + c * t by ring] at h
  have z : (∫ y in (p - c * t)..(p + c * t), g y) = 0 := by linarith
  unfold dalembert
  rw [z, fp (c * t)]
  ring

end FluxWitnessP9
