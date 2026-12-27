import Corner
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The corner `(0, 0)`: the slow waves.

There the response adds up to a fixed positive number, whatever the weights are. In polar coordinates the response along a ray is the derivative of
the bounded oscillation `cos (n ω)`, so one integration by parts gives the limit. -/
namespace FluxWitnessP10
open FluxWitnessP9b FluxWitnessP9c Filter Topology MeasureTheory Set

/-- `turn (cos ω) k = cos ((k+1) ω)`. -/
noncomputable def turn (h : ℝ) (k : ℕ) : ℝ := (Polynomial.Chebyshev.T ℝ ((k:ℤ)+1)).eval h

theorem wave_eval (h : ℝ) (k : ℕ) : wave h k = (Polynomial.Chebyshev.U ℝ k).eval h := by
  induction k using Nat.twoStepInduction with
  | zero => simp [wave]
  | one => simp [wave]
  | more k h0 h1 =>
    simp only [wave]
    push_cast at h1 ⊢
    rw [Polynomial.Chebyshev.U_add_two, h0, h1]; simp

theorem turn_deriv (h : ℝ) (k : ℕ) : HasDerivAt (fun h => turn h k) (((k:ℝ)+1) * wave h k) h := by
  have := (Polynomial.Chebyshev.T ℝ ((k:ℤ)+1)).hasDerivAt h
  rw [Polynomial.Chebyshev.T_derivative_eq_U] at this
  refine this.congr_deriv ?_
  rw [wave_eval]; simp

theorem turn_bound {h : ℝ} (h1 : |h| ≤ 1) (k : ℕ) : |turn h k| ≤ 1 := Polynomial.Chebyshev.abs_eval_T_real_le_one _ h1

theorem turn_one (k : ℕ) : turn 1 k = 1 := by simp [turn]

theorem turn_cos {h : ℝ} (h1 : |h| ≤ 1) (k : ℕ) : turn h k = Real.cos ((k+1) * Real.arccos h) := by
  have := Polynomial.Chebyshev.T_real_cos (Real.arccos h) ((k:ℤ)+1)
  rw [Real.cos_arccos (abs_le.mp h1).1 (abs_le.mp h1).2] at this
  rw [turn, this]; push_cast; rfl

theorem sin_cube (x : ℝ) : |x - Real.sin x| ≤ |x|^3 := by
  have pos {x : ℝ} (h : 0 ≤ x) : |x - Real.sin x| ≤ |x|^3 := by
    have a := Real.sin_ge_sub_cube h
    have b := Real.sin_le h
    have c : 0 ≤ x^3 := by positivity
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h]; linarith
  rcases le_total 0 x with h | h
  · exact pos h
  · have := pos (x := -x) (by linarith)
    rwa [Real.sin_neg, abs_neg, show -x - -Real.sin x = -(x - Real.sin x) by ring, abs_neg] at this

/-- The phase near the corner `(0, 0)` is `√n ρ`. -/
theorem phase {h n ρ C : ℝ} (h1 : |h| ≤ 1) (n0 : 0 < n) (ρ0 : 0 < ρ) (u : n * (1 - h) ≤ ρ^2/2) (r : |n * (1 - h) - ρ^2/2| ≤ C / n) :
    |Real.cos (n * Real.arccos h) - Real.cos (√n * ρ)| ≤ (ρ^3 + 2 * C / ρ) / √n := by
  obtain ⟨l1, l2⟩ := abs_le.mp h1
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  set w := Real.arccos h with hw
  have w0 : 0 ≤ w := Real.arccos_nonneg h
  have wp : w ≤ Real.pi := Real.arccos_le_pi h
  set y := Real.sin (w/2) with hy
  have y0 : 0 ≤ y := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sn : 0 < √n := Real.sqrt_pos.mpr n0
  have nn : √n^2 = n := Real.sq_sqrt n0.le
  have hh : 1 - h = 2 * y^2 := by
    have := Real.cos_sq (w/2)
    have e := Real.sin_sq_add_cos_sq (w/2)
    rw [show 2 * (w/2) = w by ring, hw, Real.cos_arccos l1 l2, ← hw] at this
    rw [← hy] at e; linarith
  have yb : √n * y ≤ ρ/2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, nn]; rw [hh] at u; nlinarith
  have wy : w/2 ≤ 2 * y := by
    have := Real.mul_le_sin (x := w/2) (by linarith) (by linarith)
    rw [← hy] at this
    have p := Real.pi_le_four
    have pp := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ pp] at this
    nlinarith
  have c1 : |w/2 - y| ≤ (w/2)^3/6 := by
    have a := Real.sin_ge_sub_cube (x := w/2) (by linarith)
    have b := Real.sin_le (x := w/2) (by linarith)
    rw [← hy] at a b
    rw [abs_of_nonneg (by linarith)]; linarith
  have t1 : |n * w - 2 * n * y| ≤ ρ^3 / √n := by
    rw [show n * w - 2 * n * y = 2 * n * (w/2 - y) by ring, abs_mul, abs_of_pos (by positivity), le_div_iff₀ sn]
    calc 2 * n * |w/2 - y| * √n ≤ 2 * n * ((2*y)^3/6) * √n := by
          gcongr; exact c1.trans (by gcongr)
      _ = 8/3 * (√n * y)^3 := by rw [← nn, Real.sqrt_sq sn.le]; ring
      _ ≤ 8/3 * (ρ/2)^3 := by gcongr
      _ ≤ ρ^3 := by nlinarith [pow_pos ρ0 3]
  have t2 : |2 * n * y - √n * ρ| ≤ 2 * C / ρ / √n := by
    have e : (2 * n * y - √n * ρ) * (2 * n * y + √n * ρ) = 2 * n * (n * (1 - h) - ρ^2/2) := by
      rw [hh]; linear_combination (-ρ^2) * nn
    have p : 0 < √n * ρ := by positivity
    have q : √n * ρ ≤ 2 * n * y + √n * ρ := by
      have : 0 ≤ 2 * n * y := by positivity
      linarith
    have C0 : |2 * n * (n * (1 - h) - ρ^2/2)| ≤ 2 * C := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ 2 * n * (C/n) := by gcongr
        _ = _ := by field_simp
    rw [div_div, le_div_iff₀ (by positivity)]
    calc |2 * n * y - √n * ρ| * (ρ * √n) ≤ |2 * n * y - √n * ρ| * (2 * n * y + √n * ρ) := by rw [mul_comm ρ]; gcongr
      _ = |2 * n * (n * (1 - h) - ρ^2/2)| := by rw [← e, abs_mul, abs_of_pos (p.trans_le q)]
      _ ≤ _ := C0
  calc |n * w - √n * ρ| ≤ |n * w - 2 * n * y| + |2 * n * y - √n * ρ| := abs_sub_le _ _ _
    _ ≤ _ := by rw [add_div]; gcongr

/-- The average along the ray in the direction `(c, s)`. -/
noncomputable def ray (a b c s : ℝ) (k : ℕ) (ρ : ℝ) : ℝ := symbol a b (ρ * c / √(a * (k+1))) (ρ * s / √(b * (k+1)))

/-- `-(k+1)` times the slope of `ray`. It is `ρ` up to `1/n`. -/
noncomputable def slope (a b c s : ℝ) (k : ℕ) (ρ : ℝ) : ℝ :=
  √(a * (k+1)) * c * Real.sin (ρ * c / √(a * (k+1))) + √(b * (k+1)) * s * Real.sin (ρ * s / √(b * (k+1)))

variable {a b c s β : ℝ}

theorem ray_deriv (a0 : 0 < a) (b0 : 0 < b) (c s : ℝ) (k : ℕ) (ρ : ℝ) :
    HasDerivAt (fun ρ => turn (ray a b c s k ρ) k) (-(wave (ray a b c s k ρ) k * slope a b c s k ρ)) ρ := by
  have n0 : 0 < (k:ℝ)+1 := by positivity
  have ra : 0 < √(a * (k+1)) := Real.sqrt_pos.mpr (by positivity)
  have rb : 0 < √(b * (k+1)) := Real.sqrt_pos.mpr (by positivity)
  have qa : √(a * (k+1))^2 = a * (k+1) := Real.sq_sqrt (by positivity)
  have qb : √(b * (k+1))^2 = b * (k+1) := Real.sq_sqrt (by positivity)
  have u : HasDerivAt (fun ρ => ρ * c / √(a * (k+1))) (c / √(a * (k+1))) ρ := by simpa using ((hasDerivAt_id ρ).mul_const c).div_const _
  have v : HasDerivAt (fun ρ => ρ * s / √(b * (k+1))) (s / √(b * (k+1))) ρ := by simpa using ((hasDerivAt_id ρ).mul_const s).div_const _
  have d : HasDerivAt (ray a b c s k) (a * (-Real.sin (ρ * c / √(a * (k+1))) * (c / √(a * (k+1)))) +
      b * (-Real.sin (ρ * s / √(b * (k+1))) * (s / √(b * (k+1))))) ρ := by
    have := ((u.cos.const_mul a).const_add (1 - a - b)).add (v.cos.const_mul b)
    exact this
  refine ((turn_deriv _ k).comp ρ d).congr_deriv ?_
  have ea : a * (c / √(a * (k+1))) * (k+1) = √(a * (k+1)) * c := by rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff ra.ne']; linear_combination (-c) * qa
  have eb : b * (s / √(b * (k+1))) * (k+1) = √(b * (k+1)) * s := by rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff rb.ne']; linear_combination (-s) * qb
  rw [slope, ← ea, ← eb]; ring

theorem slope_near (a0 : 0 < a) (b0 : 0 < b) (cs : c^2 + s^2 = 1) (k : ℕ) {ρ : ℝ} (ρ0 : 0 ≤ ρ) :
    |ρ - slope a b c s k ρ| ≤ ρ^3 * (1/a + 1/b) / (k+1) := by
  have n0 : 0 < (k:ℝ)+1 := by positivity
  have one {a c : ℝ} (a0 : 0 < a) (hc : c^2 ≤ 1) :
      |ρ * c^2 - √(a * (k+1)) * c * Real.sin (ρ * c / √(a * (k+1)))| ≤ ρ^3 * (1/a) / (k+1) := by
    have ra : 0 < √(a * (k+1)) := Real.sqrt_pos.mpr (by positivity)
    have qa : √(a * (k+1))^2 = a * (k+1) := Real.sq_sqrt (by positivity)
    set r := √(a * (k+1))
    have e : ρ * c^2 - r * c * Real.sin (ρ * c / r) = (r * c) * (ρ * c / r - Real.sin (ρ * c / r)) := by field_simp
    rw [e, abs_mul]
    calc |r * c| * |ρ * c / r - Real.sin (ρ * c / r)| ≤ |r * c| * |ρ * c / r|^3 := by gcongr; exact sin_cube _
      _ = ρ^3 * (c^2)^2 / r^2 := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos ra, abs_of_nonneg ρ0, ← sq_abs c]; field_simp
      _ ≤ ρ^3 * 1^2 / r^2 := by gcongr
      _ = _ := by rw [qa]; field_simp
  have h1 := one a0 (show c^2 ≤ 1 by nlinarith [sq_nonneg s])
  have h2 := one b0 (show s^2 ≤ 1 by nlinarith [sq_nonneg c])
  have e : ρ - slope a b c s k ρ = (ρ * c^2 - √(a * (k+1)) * c * Real.sin (ρ * c / √(a * (k+1)))) +
      (ρ * s^2 - √(b * (k+1)) * s * Real.sin (ρ * s / √(b * (k+1)))) := by rw [slope]; linear_combination (-ρ) * cs
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

theorem ray_cont (a b c s : ℝ) (k : ℕ) : Continuous (ray a b c s k) := by unfold ray symbol; fun_prop
theorem slope_cont (a b c s : ℝ) (k : ℕ) : Continuous (slope a b c s k) := by unfold slope; fun_prop
theorem turn_cont (k : ℕ) : Continuous fun h => turn h k := by unfold turn; fun_prop

theorem ray_flat (a0 : 0 < a) (b0 : 0 < b) (cs : c^2 + s^2 = 1) (ρ : ℝ) :
    (∀ k : ℕ, ((k:ℝ)+1) * (1 - ray a b c s k ρ) ≤ ρ^2/2) ∧
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, |((k:ℝ)+1) * (1 - ray a b c s k ρ) - ρ^2/2| ≤ C / (k+1) := by
  have e (k : ℕ) : ((k:ℝ)+1) * (1 - ray a b c s k ρ) = ((k:ℝ)+1) * (a * (1 - Real.cos (ρ * c / √(a * (k+1))))) +
      ((k:ℝ)+1) * (b * (1 - Real.cos (ρ * s / √(b * (k+1))))) := by rw [ray, symbol]; ring
  have q : ρ^2/2 = (ρ*c)^2/2 + (ρ*s)^2/2 := by linear_combination (-ρ^2/2) * cs
  refine ⟨fun k => ?_, (ρ*c)^4/a + (ρ*s)^4/b, ?_⟩
  · rw [e, q]; exact add_le_add (flat_bound a0 _ k).2 (flat_bound b0 _ k).2
  · filter_upwards [flat_rate a0 (ρ*c), flat_rate b0 (ρ*s)] with k h1 h2
    rw [e, q, show ∀ x y z w : ℝ, x + y - (z + w) = (x - z) + (y - w) by intros; ring]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

theorem gauss_pow (β0 : 0 < β) (m : ℕ) : Integrable fun ρ : ℝ => ρ^m * Real.exp (-β * ρ^2) := by
  have := integrable_rpow_mul_exp_neg_mul_sq β0 (s := m) (by have : (0:ℝ) ≤ m := by positivity
                                                             linarith)
  simpa using this

theorem ray_split (a0 : 0 < a) (b0 : 0 < b) (ab : a + b ≤ 1) (β0 : 0 < β) (cs : c^2 + s^2 = 1) (k : ℕ) :
    ∫ ρ in Ioi (0:ℝ), ρ * (Real.exp (-β * ρ^2) * wave (ray a b c s k ρ) k) =
      1 - (∫ ρ in Ioi (0:ℝ), 2 * β * (ρ * Real.exp (-β * ρ^2)) * turn (ray a b c s k ρ) k) +
      ∫ ρ in Ioi (0:ℝ), Real.exp (-β * ρ^2) * (wave (ray a b c s k ρ) k * (ρ - slope a b c s k ρ)) := by
  have h1 ρ : |ray a b c s k ρ| ≤ 1 := symbol_small a0 b0 ab _ _
  have cw : Continuous fun ρ => wave (ray a b c s k ρ) k := (wave_continuous k).comp (ray_cont a b c s k)
  have ct : Continuous fun ρ => turn (ray a b c s k ρ) k := (turn_cont k).comp (ray_cont a b c s k)
  have cs' := slope_cont a b c s k
  have n0 : 0 < (k:ℝ)+1 := by positivity
  have i1 : IntegrableOn (fun ρ => 2 * β * (ρ * Real.exp (-β * ρ^2)) * turn (ray a b c s k ρ) k) (Ioi 0) := by
    have := ((gauss_pow β0 1).const_mul (2*β)).mul_bdd (c := (1:ℝ)) ct.aestronglyMeasurable (Eventually.of_forall fun ρ => turn_bound (h1 ρ) k)
    simpa using this.integrableOn
  have i2 : IntegrableOn (fun ρ => ρ * (Real.exp (-β * ρ^2) * wave (ray a b c s k ρ) k)) (Ioi 0) := by
    have := (gauss_pow β0 1).mul_bdd (c := (k:ℝ)+1) cw.aestronglyMeasurable (Eventually.of_forall fun ρ => wave_bound (h1 ρ) k)
    simpa [mul_assoc] using this.integrableOn
  have i3 : IntegrableOn (fun ρ => Real.exp (-β * ρ^2) * (wave (ray a b c s k ρ) k * (ρ - slope a b c s k ρ))) (Ioi 0) := by
    refine Integrable.mono' ((gauss_pow β0 3).mul_const (1/a+1/b)).integrableOn (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_mul]
    calc _ ≤ Real.exp (-β * ρ^2) * (((k:ℝ)+1) * (ρ^3 * (1/a + 1/b) / (k+1))) := by
          gcongr
          · exact wave_bound (h1 ρ) k
          · exact slope_near a0 b0 cs k (le_of_lt hρ)
      _ = _ := by field_simp
  have key : ∫ ρ in Ioi (0:ℝ), (2 * β * (ρ * Real.exp (-β * ρ^2)) * turn (ray a b c s k ρ) k + (ρ * (Real.exp (-β * ρ^2) * wave (ray a b c s k ρ) k) -
      Real.exp (-β * ρ^2) * (wave (ray a b c s k ρ) k * (ρ - slope a b c s k ρ)))) = 1 := by
    have F (ρ : ℝ) : HasDerivAt (fun ρ => -(Real.exp (-β * ρ^2) * turn (ray a b c s k ρ) k)) (2 * β * (ρ * Real.exp (-β * ρ^2)) * turn (ray a b c s k ρ) k +
        (ρ * (Real.exp (-β * ρ^2) * wave (ray a b c s k ρ) k) - Real.exp (-β * ρ^2) * (wave (ray a b c s k ρ) k * (ρ - slope a b c s k ρ)))) ρ := by
      have e : HasDerivAt (fun ρ => Real.exp (-β * ρ^2)) (Real.exp (-β * ρ^2) * (-β * (2 * ρ))) ρ := by
        have := ((hasDerivAt_pow 2 ρ).const_mul (-β)).exp
        simpa using this
      refine (e.mul (ray_deriv a0 b0 c s k ρ)).neg.congr_deriv ?_
      ring
    have lim : Tendsto (fun ρ => -(Real.exp (-β * ρ^2) * turn (ray a b c s k ρ) k)) atTop (𝓝 0) := by
      have g : Tendsto (fun ρ : ℝ => Real.exp (-β * ρ^2)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith)
      refine squeeze_zero_norm (fun ρ => ?_) g
      rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (turn_bound (h1 ρ) k)
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun ρ _ => F ρ) (i1.add (i2.sub i3)) lim
    rw [this]
    simp only [ray, symbol, zero_mul, zero_div, Real.cos_zero]
    rw [show 1 - a - b + a * 1 + b * 1 = 1 by ring, turn_one]; simp
  have key' := (integral_add i1 (i2.sub i3)).symm.trans key
  have sb := integral_sub i2 i3
  simp only [Pi.sub_apply] at key'
  rw [sb] at key'
  linarith

theorem ray_bound (a0 : 0 < a) (b0 : 0 < b) (ab : a + b ≤ 1) (β0 : 0 < β) : ∃ C, ∀ c s : ℝ, c^2 + s^2 = 1 → ∀ k : ℕ,
    |∫ ρ in Ioi (0:ℝ), ρ * (Real.exp (-β * ρ^2) * wave (ray a b c s k ρ) k)| ≤ C := by
  refine ⟨1 + (∫ ρ in Ioi (0:ℝ), 2 * β * (ρ * Real.exp (-β * ρ^2))) + ∫ ρ in Ioi (0:ℝ), ρ^3 * Real.exp (-β * ρ^2) * (1/a+1/b), fun c s cs k => ?_⟩
  have h1 ρ : |ray a b c s k ρ| ≤ 1 := symbol_small a0 b0 ab _ _
  rw [ray_split a0 b0 ab β0 cs]
  have t1 : |∫ ρ in Ioi (0:ℝ), 2 * β * (ρ * Real.exp (-β * ρ^2)) * turn (ray a b c s k ρ) k| ≤ ∫ ρ in Ioi (0:ℝ), 2 * β * (ρ * Real.exp (-β * ρ^2)) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (g := fun ρ => 2 * β * (ρ * Real.exp (-β * ρ^2))) (Integrable.integrableOn (by simpa using (gauss_pow β0 1).const_mul (2*β))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have : 0 < ρ := hρ
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (turn_bound (h1 ρ) k)
  have t2 : |∫ ρ in Ioi (0:ℝ), Real.exp (-β * ρ^2) * (wave (ray a b c s k ρ) k * (ρ - slope a b c s k ρ))| ≤
      ∫ ρ in Ioi (0:ℝ), ρ^3 * Real.exp (-β * ρ^2) * (1/a+1/b) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((gauss_pow β0 3).mul_const (1/a+1/b)).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have n0 : 0 < (k:ℝ)+1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_mul]
    calc _ ≤ Real.exp (-β * ρ^2) * (((k:ℝ)+1) * (ρ^3 * (1/a + 1/b) / (k+1))) := by
          gcongr
          · exact wave_bound (h1 ρ) k
          · exact slope_near a0 b0 cs k (le_of_lt hρ)
      _ = _ := by field_simp
  rw [abs_le] at *
  constructor <;> linarith

/-- An oscillation of growing speed adds up to nothing. -/
theorem fast_cos (f : ℝ → ℝ) (hf : Integrable f) : Tendsto (fun k : ℕ => ∫ ρ, f ρ * Real.cos (√((k:ℝ)+1) * ρ)) atTop (𝓝 0) := by
  have r := Real.tendsto_integral_exp_smul_cocompact (fun ρ => (f ρ : ℂ))
  have g : Tendsto (fun k : ℕ => √((k:ℝ)+1) / (2 * Real.pi)) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atTop_le_cocompact
    refine Tendsto.atTop_div_const (by positivity) ?_
    exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have := (Complex.continuous_re.tendsto _).comp (r.comp g)
  rw [Complex.zero_re] at this
  refine this.congr fun k => ?_
  simp only [Function.comp_apply]
  have i : Integrable fun v : ℝ => Real.fourierChar (-(v * (√((k:ℝ)+1) / (2 * Real.pi)))) • (f v : ℂ) := by
    refine (Integrable.norm hf).mono' ?_ (Eventually.of_forall fun v => by simp)
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.ofReal.aestronglyMeasurable
  have q := integral_re i
  simp only [RCLike.re_eq_complex_re] at q
  rw [← q]
  congr 1; funext v
  rw [Circle.smul_def, smul_eq_mul, Complex.re_mul_ofReal, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, mul_comm]
  congr 1
  rw [show 2 * Real.pi * -(v * (√((k:ℝ)+1) / (2 * Real.pi))) = -(√((k:ℝ)+1) * v) by field_simp, Real.cos_neg]

theorem ray_limit (a0 : 0 < a) (b0 : 0 < b) (ab : a + b < 1) (β0 : 0 < β) (cs : c^2 + s^2 = 1) :
    Tendsto (fun k : ℕ => ∫ ρ in Ioi (0:ℝ), ρ * (Real.exp (-β * ρ^2) * wave (ray a b c s k ρ) k)) atTop (𝓝 1) := by
  have h1 k ρ : |ray a b c s k ρ| ≤ 1 := symbol_small a0 b0 ab.le _ _
  have low k ρ : 1 - 2 * (a + b) ≤ ray a b c s k ρ := by
    have u := Real.neg_one_le_cos (ρ * c / √(a * (k+1)))
    have v := Real.neg_one_le_cos (ρ * s / √(b * (k+1)))
    rw [ray, symbol]; nlinarith
  have isq : Tendsto (fun k : ℕ => 1/√((k:ℝ)+1)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp inv_limit
    simpa [Function.comp_def] using this
  have t1 : Tendsto (fun k : ℕ => ∫ ρ in Ioi (0:ℝ), 2 * β * (ρ * Real.exp (-β * ρ^2)) * turn (ray a b c s k ρ) k) atTop (𝓝 0) := by
    have gi : IntegrableOn (fun ρ : ℝ => 2 * β * (ρ * Real.exp (-β * ρ^2))) (Ioi 0) := by simpa using ((gauss_pow β0 1).const_mul (2*β)).integrableOn
    have z := fast_cos _ (gi.integrable_indicator measurableSet_Ioi)
    have z' : Tendsto (fun k : ℕ => ∫ ρ in Ioi (0:ℝ), 2 * β * (ρ * Real.exp (-β * ρ^2)) * Real.cos (√((k:ℝ)+1) * ρ)) atTop (𝓝 0) := by
      refine z.congr fun k => ?_
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; funext ρ
      by_cases hρ : ρ ∈ Ioi (0:ℝ) <;> simp [hρ]
    have d : Tendsto (fun k : ℕ => ∫ ρ in Ioi (0:ℝ), 2 * β * (ρ * Real.exp (-β * ρ^2)) * (turn (ray a b c s k ρ) k - Real.cos (√((k:ℝ)+1) * ρ))) atTop (𝓝 0) := by
      have zz : (0:ℝ) = ∫ ρ in Ioi (0:ℝ), (0:ℝ) := by simp
      conv => rhs; rhs; rw [zz]
      refine tendsto_integral_of_dominated_convergence (fun ρ => 2 * β * (ρ * Real.exp (-β * ρ^2)) * 2) (fun k => ?_) (gi.mul_const 2) (fun k => ?_) ?_
      · have := (turn_cont k).comp (ray_cont a b c s k)
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
        have : 0 < ρ := hρ
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        gcongr
        refine (abs_sub _ _).trans ?_
        linarith [turn_bound (h1 k ρ) k, Real.abs_cos_le_one (√((k:ℝ)+1) * ρ)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
        obtain ⟨u, C, hC⟩ := ray_flat a0 b0 cs ρ
        have : Tendsto (fun k : ℕ => turn (ray a b c s k ρ) k - Real.cos (√((k:ℝ)+1) * ρ)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using isq.const_mul (ρ^3 + 2 * C / ρ))
          filter_upwards [hC] with k hk
          rw [turn_cos (h1 k ρ), Real.norm_eq_abs]
          exact (phase (h1 k ρ) (by positivity) hρ (u k) hk).trans (le_of_eq (by ring))
        have := this.const_mul (2 * β * (ρ * Real.exp (-β * ρ^2)))
        rwa [mul_zero] at this
    have := d.add z'
    rw [add_zero] at this
    refine this.congr fun k => ?_
    rw [← integral_add]
    · congr 1; funext ρ; ring
    · refine Integrable.mul_bdd (c := (2:ℝ)) gi ?_ (Eventually.of_forall fun ρ => ?_)
      · have := (turn_cont k).comp (ray_cont a b c s k)
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · refine (abs_sub _ _).trans ?_
        linarith [turn_bound (h1 k ρ) k, Real.abs_cos_le_one (√((k:ℝ)+1) * ρ)]
    · exact Integrable.mul_bdd (c := (1:ℝ)) gi (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ρ => Real.abs_cos_le_one _)
  have t2 : Tendsto (fun k : ℕ => ∫ ρ in Ioi (0:ℝ), Real.exp (-β * ρ^2) * (wave (ray a b c s k ρ) k * (ρ - slope a b c s k ρ))) atTop (𝓝 0) := by
    have zz : (0:ℝ) = ∫ ρ in Ioi (0:ℝ), (0:ℝ) := by simp
    conv => rhs; rhs; rw [zz]
    refine tendsto_integral_of_dominated_convergence (fun ρ => ρ^3 * Real.exp (-β * ρ^2) * (1/a+1/b)) (fun k => ?_)
      ((gauss_pow β0 3).mul_const (1/a+1/b)).integrableOn (fun k => ?_) ?_
    · have := (wave_continuous k).comp (ray_cont a b c s k)
      have := slope_cont a b c s k
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have n0 : 0 < (k:ℝ)+1 := by positivity
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_mul]
      calc _ ≤ Real.exp (-β * ρ^2) * (((k:ℝ)+1) * (ρ^3 * (1/a + 1/b) / (k+1))) := by
            gcongr
            · exact wave_bound (h1 k ρ) k
            · exact slope_near a0 b0 cs k (le_of_lt hρ)
        _ = _ := by field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have ρ0 : 0 < ρ := hρ
      obtain ⟨u, C, hC⟩ := ray_flat a0 b0 cs ρ
      set m := (1 - (a+b)) * (ρ^2/2) with hm
      have m0 : 0 < m := by have : 0 < 1 - (a+b) := by linarith
                            positivity
      have small : ∀ᶠ k : ℕ in atTop, |C| / ((k:ℝ)+1) ≤ ρ^2/4 := by
        have := (inv_limit.const_mul |C|).eventually (gt_mem_nhds (show |C| * 0 < ρ^2/4 by simp; positivity))
        exact this.mono fun k h => by rw [div_eq_mul_one_div]; exact h.le
      have z : Tendsto (fun k : ℕ => wave (ray a b c s k ρ) k * (ρ - slope a b c s k ρ)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using isq.const_mul (1/√m * (ρ^3 * (1/a+1/b))))
        filter_upwards [hC, small] with k hk sk
        have n0 : 0 < (k:ℝ)+1 := by positivity
        have sn : 0 < √((k:ℝ)+1) := Real.sqrt_pos.mpr n0
        have sm : 0 < √m := Real.sqrt_pos.mpr m0
        have l := low k ρ
        have up : ρ^2/4 ≤ ((k:ℝ)+1) * (1 - ray a b c s k ρ) := by
          have : C / ((k:ℝ)+1) ≤ |C| / ((k:ℝ)+1) := by gcongr; exact le_abs_self C
          have := (abs_le.mp hk).1
          linarith
        have f := wave_fine (h1 k ρ) (s := √m / √((k:ℝ)+1)) (by positivity) (by
          rw [div_pow, Real.sq_sqrt m0.le, Real.sq_sqrt n0.le, div_le_iff₀ n0, hm]
          have : 0 < 1 - (a+b) := by linarith
          have : 2 * (1 - (a+b)) ≤ 1 + ray a b c s k ρ := by linarith
          have := mul_le_mul this up (by positivity) (by linarith)
          nlinarith) k
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc _ ≤ 1/(√m / √((k:ℝ)+1)) * (ρ^3 * (1/a+1/b) / (k+1)) := by
              gcongr; exact slope_near a0 b0 cs k ρ0.le
          _ = _ := by
              have : ((k:ℝ)+1) = √((k:ℝ)+1)^2 := (Real.sq_sqrt n0.le).symm
              field_simp
              rw [← this]
      have := z.const_mul (Real.exp (-β * ρ^2))
      rwa [mul_zero] at this
  have := (t1.const_sub 1).add t2
  rw [sub_zero, add_zero] at this
  exact this.congr fun k => (ray_split a0 b0 ab.le β0 cs k).symm

/-- **The slow waves.** With a Gaussian weight in the frequencies the response adds up to `2π`, whatever the weights `a` and `b` are. -/
theorem cone_limit (a0 : 0 < a) (b0 : 0 < b) (ab : a + b < 1) (β0 : 0 < β) :
    Tendsto (fun k : ℕ => ∫ p : ℝ × ℝ, Real.exp (-β * p.1^2) * Real.exp (-β * p.2^2) *
      wave (symbol a b (p.1 / √(a * (k+1))) (p.2 / √(b * (k+1)))) k) atTop (𝓝 (2 * Real.pi)) := by
  have cs θ : Real.cos θ^2 + Real.sin θ^2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
  have e (k : ℕ) : ∫ p : ℝ × ℝ, Real.exp (-β * p.1^2) * Real.exp (-β * p.2^2) * wave (symbol a b (p.1 / √(a * (k+1))) (p.2 / √(b * (k+1)))) k =
      ∫ θ in Ioo (-Real.pi) Real.pi, ∫ ρ in Ioi (0:ℝ), ρ * (Real.exp (-β * ρ^2) * wave (ray a b (Real.cos θ) (Real.sin θ) k ρ) k) := by
    have cc : Continuous fun q : ℝ × ℝ => wave (ray a b (Real.cos q.2) (Real.sin q.2) k q.1) k := by
      refine (wave_continuous k).comp ?_
      unfold ray symbol; fun_prop
    rw [← integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Eq.trans ?_ (integral_prod_symm (fun q : ℝ × ℝ => q.1 * (Real.exp (-β * q.1^2) * wave (ray a b (Real.cos q.2) (Real.sin q.2) k q.1) k)) ?_)
    · congr 1; funext q
      rw [polarCoord_symm_apply, ← Real.exp_add]
      simp only [smul_eq_mul, ray]
      rw [show -β * (q.1 * Real.cos q.2)^2 + -β * (q.1 * Real.sin q.2)^2 = -β * q.1^2 by linear_combination (-β * q.1^2) * cs q.2]
    · have g : Integrable (fun q : ℝ × ℝ => (q.1^1 * Real.exp (-β * q.1^2)) * 1) ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
        (gauss_pow β0 1).integrableOn.integrable.mul_prod (g := fun _ : ℝ => (1:ℝ)) (integrable_const 1)
      have := g.mul_bdd (c := (k:ℝ)+1) cc.aestronglyMeasurable (Eventually.of_forall fun q => wave_bound (symbol_small a0 b0 ab.le _ _) k)
      simpa [mul_assoc] using this
  simp_rw [e]
  obtain ⟨C, hC⟩ := ray_bound (β := β) a0 b0 ab.le β0
  rw [show 2 * Real.pi = ∫ θ in Ioo (-Real.pi) Real.pi, (1:ℝ) by simp [Real.pi_pos.le]; ring]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => ?_) (integrable_const C)
    (fun k => Eventually.of_forall fun θ => hC _ _ (cs θ) k) (Eventually.of_forall fun θ => ray_limit a0 b0 ab β0 (cs θ))
  refine StronglyMeasurable.aestronglyMeasurable ?_
  refine StronglyMeasurable.integral_prod_right' (f := fun q : ℝ × ℝ => q.2 * (Real.exp (-β * q.2^2) * wave (ray a b (Real.cos q.1) (Real.sin q.1) k q.2) k)) ?_
  refine Continuous.stronglyMeasurable ?_
  have : Continuous fun q : ℝ × ℝ => wave (ray a b (Real.cos q.1) (Real.sin q.1) k q.2) k := by
    refine (wave_continuous k).comp ?_
    unfold ray symbol; fun_prop
  fun_prop
end FluxWitnessP10
