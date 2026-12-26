import Cone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The two middle frequencies. Each has a ridge along the curve `a (1 - cos x) = b (1 - cos y)`, and the ridge alone gives three quarters of
the full logarithm. That is enough. -/
namespace FluxWitnessP9c
open Real

/-- The ridge: for small `y` the point `X` with `a (1 - cos X) = b (1 - cos y)`. -/
theorem ridge {a b y : ℝ} (a0 : 0 < a) (b0 : 0 < b) (y0 : 0 < y) (y1 : y ≤ 1/2) (small : √b * y ≤ √a / 4) :
    ∃ X, 0 < X ∧ √b * y ≤ 2 * (√a * X) ∧ √a * X ≤ 21/20 * (√b * y) ∧ a * sin (X/2)^2 = b * sin (y/2)^2 := by
  have sa : 0 < √a := Real.sqrt_pos.mpr a0
  have sb : 0 < √b := Real.sqrt_pos.mpr b0
  set z := √b / √a * sin (y/2) with hz
  have s0 : 0 < sin (y/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  have s1 : sin (y/2) ≤ y/2 := Real.sin_le (by linarith)
  have s2 : y/4 ≤ sin (y/2) := by
    have := Real.sin_gt_sub_cube (x := y/2) (by linarith)
    nlinarith [mul_pos y0 y0, mul_pos (mul_pos y0 y0) y0]
  have z0 : 0 < z := by positivity
  have z1 : z ≤ 1/8 := by
    have h : √b * y / √a ≤ 1/4 := by rw [div_le_iff₀ sa]; linarith
    calc z ≤ √b / √a * (y/2) := mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = (√b * y) / √a / 2 := by ring
      _ ≤ 1/8 := by linarith
  set W := arcsin z with hW
  have W0 : 0 < W := Real.arcsin_pos.mpr z0
  have sW : sin W = z := Real.sin_arcsin (by linarith) (by linarith)
  have Wl : z ≤ W := by rw [← sW]; exact Real.sin_le W0.le
  have Wpi : W ≤ π/2 := Real.arcsin_le_pi_div_two _
  have Wh : W ≤ 1/2 := by
    have h := Real.mul_le_sin W0.le Wpi
    rw [sW] at h
    have h2 : 1/2 ≤ 2/π := by rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith [mul_le_mul_of_nonneg_right h2 W0.le]
  have Wu : W ≤ 21/20 * z := by
    have h := Real.sin_gt_sub_cube W0
    rw [sW] at h
    nlinarith [mul_pos W0 W0, mul_le_mul Wh Wh W0.le (by norm_num)]
  refine ⟨2*W, by linarith, ?_, ?_, ?_⟩
  · have : √a * z = √b * sin (y/2) := by rw [hz]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left Wl sa.le, mul_le_mul_of_nonneg_left s2 sb.le]
  · have : √a * z = √b * sin (y/2) := by rw [hz]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left Wu sa.le, mul_le_mul_of_nonneg_left s1 sb.le]
  · rw [mul_div_cancel_left₀ W two_ne_zero, sW, hz, mul_pow, div_pow, Real.sq_sqrt a0.le, Real.sq_sqrt b0.le]
    field_simp

/-- Distance from the ridge. -/
theorem ridge_near {a b x y X : ℝ} (a0 : 0 < a) (X0 : 0 < X) (x0 : 0 ≤ x) (h : a * sin (X/2)^2 = b * sin (y/2)^2) :
    |2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y))| ≤ a * |x - X| * (x + X) := by
  have c (t : ℝ) : 1 - cos t = 2 * sin (t/2)^2 := by
    have := Real.cos_sq_add_sin_sq (t/2)
    have h2 : cos t = 2 * cos (t/2)^2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
    linarith
  have e : 2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) = 4 * a * (sin ((x-X)/2) * sin ((x+X)/2)) := by
    rw [c, c]
    have : sin ((x-X)/2) * sin ((x+X)/2) = sin (x/2)^2 - sin (X/2)^2 := by
      rw [show (x-X)/2 = x/2 - X/2 by ring, show (x+X)/2 = x/2 + X/2 by ring, Real.sin_sub, Real.sin_add]
      have h1 := Real.cos_sq_add_sin_sq (x/2)
      have h2 := Real.cos_sq_add_sin_sq (X/2)
      linear_combination (sin (x/2)^2) * h2 - (sin (X/2)^2) * h1
    rw [this]; linear_combination 4 * h
  have s1 : |sin ((x-X)/2)| ≤ |x-X|/2 := by
    have := Real.abs_sin_le_abs (x := (x-X)/2)
    rwa [abs_div, abs_two] at this
  have s2 : |sin ((x+X)/2)| ≤ (x+X)/2 := by
    have := Real.abs_sin_le_abs (x := (x+X)/2)
    rwa [abs_of_nonneg (show 0 ≤ (x+X)/2 by linarith)] at this
  rw [e, abs_mul (4 * a), abs_mul (sin _), abs_of_pos (show 0 < 4 * a by linarith)]
  calc _ ≤ 4 * a * (|x-X|/2 * ((x+X)/2)) := by gcongr
    _ = _ := by ring

/-- `∫ e / (e² + l² t²)` over a window around the ridge. -/
theorem window {l e ν X : ℝ} (l0 : 0 < l) (e0 : 0 < e) (h : 20 * e ≤ l * ν) :
    19/20 * π / l ≤ ∫ x in (X-ν)..(X+ν), e / (e^2 + l^2 * (x-X)^2) := by
  have ν0 : 0 < ν := by by_contra hn; nlinarith [mul_nonneg l0.le (show 0 ≤ -ν by linarith)]
  have e1 : ∫ x in (X-ν)..(X+ν), e / (e^2 + l^2 * (x-X)^2) = ∫ t in (-ν)..ν, e / (e^2 + l^2 * t^2) := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => e / (e^2 + l^2 * t^2)) X]; congr 1 <;> ring
  have e2 : ∫ t in (-ν)..ν, e / (e^2 + l^2 * t^2) = e * ∫ t in (-ν)..ν, 1 / (e^2 + l^2 * t^2) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
  rw [e1, e2, integral_arctan l e (-ν) ν l0 e0, show l * -ν / e = -(l * ν / e) by ring, Real.arctan_neg]
  have z : 20 ≤ l * ν / e := by rw [le_div_iff₀ e0]; exact h
  have b := arctan_lower (z := l * ν / e) (by linarith)
  have i : 1 / (l*ν/e) ≤ 1/20 := by gcongr
  have p := Real.pi_gt_three
  have : 19/20 * (π/2) ≤ arctan (l * ν / e) := by linarith
  have r : e * ((arctan (l*ν/e) - -arctan (l*ν/e)) / (l*e)) = 2 * arctan (l*ν/e) / l := by field_simp; ring
  rw [r, div_le_div_iff_of_pos_right l0]
  linarith

theorem square_strip {ε c d : ℝ} (ε0 : 0 ≤ ε) (c0 : 0 ≤ c) (cd : c ≤ d) (dε : d ≤ ε) {F : ℝ → ℝ → ℝ} (hF : Cont F)
    (pos : ∀ x ∈ Set.Icc 0 ε, ∀ y ∈ Set.Icc 0 ε, 0 ≤ F x y) {g : ℝ → ℝ} (hg : IntervalIntegrable g MeasureTheory.volume c d)
    (h : ∀ y ∈ Set.Icc c d, g y ≤ ∫ x in (0:ℝ)..ε, F x y) : ∫ y in c..d, g y ≤ square ε F := by
  calc ∫ y in c..d, g y ≤ ∫ y in c..d, ∫ x in (0:ℝ)..ε, F x y :=
        intervalIntegral.integral_mono_on cd hg ((hF.inner 0 ε).intervalIntegrable _ _) h
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_interval c0 cd dε ?_ ((hF.inner 0 ε).intervalIntegrable _ _)
        refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy => ?_)
        exact intervalIntegral.integral_nonneg ε0 fun x hx => pos x hx y ⟨hy.1.le, hy.2⟩

theorem ridge_point {a b x y X e τ : ℝ} (a0 : 0 < a) (X0 : 0 < X) (h : a * sin (X/2)^2 = b * sin (y/2)^2) (e0 : 0 < e) (hτ : |τ| ≤ e/25)
    (hx : x ∈ Set.Icc (X-X/20) (X+X/20)) : 20/21 * (e / (e^2 + (a * (41/20 * X))^2 * (x-X)^2)) ≤
      poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + τ) e := by
  have near := ridge_near (y := y) (b := b) a0 X0 (by linarith [hx.1] : 0 ≤ x) h
  set D := 2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y))
  set l := a * (41/20 * X) with hl
  have D1 : |D| ≤ l * |x-X| := by
    refine near.trans ?_
    have : x + X ≤ 41/20 * X := by linarith [hx.2]
    calc a * |x-X| * (x+X) ≤ a * |x-X| * (41/20 * X) := by gcongr
      _ = _ := by rw [hl]; ring
  have D2 : D^2 ≤ l^2 * (x-X)^2 := by
    rw [← sq_abs D, ← sq_abs (x-X), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) D1 2
  have T2 : τ^2 ≤ e^2/625 := by
    rw [← sq_abs τ]
    calc |τ|^2 ≤ (e/25)^2 := pow_le_pow_left₀ (abs_nonneg _) hτ 2
      _ = _ := by ring
  have den : (D+τ)^2 + e^2 ≤ 21/20 * (e^2 + l^2 * (x-X)^2) := by nlinarith [sq_nonneg (D - 20*τ)]
  unfold poleIm
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left den e0.le
  linarith

theorem lead {p q y ε l X : ℝ} (p0 : 0 < p) (q0 : 0 < q) (y0 : 0 < y) (ε0 : 0 < ε) (l0 : 0 < l) (hl : l = 41/20 * p * (p * X))
    (h : p * X ≤ 21/20 * (q * y)) : 3 * π * ε^2 / (8 * (p * q)) * (1/y) ≤ (19/20)^2 * ε^2 * (20/21) * (19/20 * π / l) := by
  have k : l ≤ (p*q) * y * (21*41/400) := by rw [hl]; nlinarith [mul_le_mul_of_nonneg_left h p0.le]
  have m0 : 0 < (p*q) * y := by positivity
  have t0 : 0 < π * ε^2 := by have := Real.pi_pos; positivity
  have e1 : 3 * π * ε^2 / (8 * (p * q)) * (1/y) = (π * ε^2) * (3/8 / ((p*q) * y)) := by field_simp
  have e2 : (19/20)^2 * ε^2 * (20/21) * (19/20 * π / l) = (π * ε^2) * ((19/20)^3 * (20/21) / l) := by field_simp
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ t0.le
  rw [div_le_div_iff₀ m0 l0]
  nlinarith

/-- **A middle frequency gives at least three quarters of the full logarithm.** -/
theorem saddle {a b ε : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ε0 : 0 < ε) (ε1 : ε ≤ 1/2) : ∃ C e1, 0 < e1 ∧ ∀ e τ, 0 < e → e ≤ e1 → |τ| ≤ e/25 →
    ε^2 * (3 * π / (16 * (√a * √b))) * log (1/e) - C ≤
      square ε (fun x y => (ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + τ) e) := by
  have sa : 0 < √a := Real.sqrt_pos.mpr a0
  have sb : 0 < √b := Real.sqrt_pos.mpr b0
  have qa : √a * √a = a := Real.mul_self_sqrt a0.le
  have qb : √b * √b = b := Real.mul_self_sqrt b0.le
  set d := min (ε/20) (√a * ε / (25 * √b)) with hd
  have d0 : 0 < d := by rw [hd]; positivity
  have d1 : d ≤ ε/20 := min_le_left _ _
  have d2 : √b * d ≤ √a * ε / 25 := by
    have := min_le_right (ε/20) (√a * ε / (25 * √b))
    rw [← hd, le_div_iff₀ (by positivity)] at this
    linarith
  set B := 3 * π * ε^2 / (8 * (√a * √b)) with hB
  have B0 : 0 < B := by have := Real.pi_pos; positivity
  refine ⟨- (B * (log d - log (800/b) / 2)), b * d^2 / 800, by positivity, fun e τ e0 he hτ => ?_⟩
  set c := √(800 * e / b) with hc
  have c0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have c2 : c^2 = 800 * e / b := Real.sq_sqrt (by positivity)
  have cd : c ≤ d := by
    rw [hc, Real.sqrt_le_left d0.le, div_le_iff₀ b0]; linarith
  let F : ℝ → ℝ → ℝ := fun x y => (ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + τ) e
  have cu : Cont fun x y => 2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + τ := by unfold Cont; fun_prop
  have cF : Cont F := Continuous.mul (by fun_prop) (cont_pole cu e0.ne').2
  have pos : ∀ x ∈ Set.Icc 0 ε, ∀ y ∈ Set.Icc 0 ε, 0 ≤ F x y := fun x hx y hy =>
    mul_nonneg (mul_nonneg (by linarith [hx.2]) (by linarith [hy.2])) (div_nonneg e0.le (by positivity))
  have inner : ∀ y ∈ Set.Icc c d, B * (1/y) ≤ ∫ x in (0:ℝ)..ε, F x y := by
    intro y hy
    have y0 : 0 < y := lt_of_lt_of_le c0 hy.1
    have by1 : √b * y ≤ √a * ε / 25 := (mul_le_mul_of_nonneg_left hy.2 sb.le).trans d2
    obtain ⟨X, X0, X1, X2, X3⟩ := ridge a0 b0 y0 (by linarith [hy.2]) (by nlinarith)
    have Xs : X ≤ 21/500 * ε := by
      have : √a * X ≤ √a * (21/500 * ε) := by linarith
      exact le_of_mul_le_mul_left this sa
    set l := a * (41/20 * X) with hl
    have l0 : 0 < l := by positivity
    have ce : 800 * e ≤ b * y^2 := by
      have : c^2 ≤ y^2 := pow_le_pow_left₀ c0.le hy.1 2
      rw [c2, div_le_iff₀ b0] at this; linarith
    have wide : 20 * e ≤ l * (X/20) := by
      have h1 : (√b * y)^2 ≤ (2 * (√a * X))^2 := pow_le_pow_left₀ (by positivity) X1 2
      have h2 : (√b * y)^2 = b * y^2 := by rw [mul_pow, sq (√b), qb]
      have h3 : (2 * (√a * X))^2 = 4 * (a * X^2) := by rw [mul_pow, mul_pow, sq (√a), qa]; ring
      rw [h2, h3] at h1
      have : l * (X/20) = 41/400 * (a * X^2) := by rw [hl]; ring
      rw [this]; nlinarith
    have w := window (X := X) l0 e0 wide
    have cw : Continuous fun x => e / (e^2 + l^2 * (x-X)^2) := Continuous.div continuous_const (by fun_prop) fun x => by positivity
    calc B * (1/y) ≤ (19/20)^2 * ε^2 * (20/21) * (19/20 * π / l) := by
          exact lead sa sb y0 ε0 l0 (by rw [hl]; nth_rewrite 1 [← qa]; ring) X2
      _ ≤ (19/20)^2 * ε^2 * (20/21) * ∫ x in (X-X/20)..(X+X/20), e / (e^2 + l^2 * (x-X)^2) := by gcongr
      _ = ∫ x in (X-X/20)..(X+X/20), (19/20)^2 * ε^2 * (20/21) * (e / (e^2 + l^2 * (x-X)^2)) := by rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ x in (X-X/20)..(X+X/20), F x y := by
          refine intervalIntegral.integral_mono_on (by linarith) ((continuous_const.mul cw).intervalIntegrable _ _) ((cF.left y).intervalIntegrable _ _)
            fun x hx => ?_
          have x0 : 0 ≤ x := by linarith [hx.1]
          have p := ridge_point (y := y) (b := b) a0 X0 X3 e0 hτ hx
          have lam : (19/20)^2 * ε^2 ≤ (ε-x)*(ε-y) := by
            have h1 : 19/20 * ε ≤ ε - x := by linarith [hx.2]
            have h2 : 19/20 * ε ≤ ε - y := by linarith [hy.2]
            nlinarith [mul_le_mul h1 h2 (by positivity) (by linarith)]
          calc _ = (19/20)^2 * ε^2 * (20/21 * (e / (e^2 + l^2 * (x-X)^2))) := by ring
            _ ≤ _ := mul_le_mul lam p (by positivity) (le_trans (by positivity) lam)
      _ ≤ ∫ x in (0:ℝ)..ε, F x y := by
          refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_ ((cF.left y).intervalIntegrable _ _)
          refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
          exact pos x ⟨hx.1.le, hx.2⟩ y ⟨y0.le, by linarith [hy.2]⟩
  have ci : IntervalIntegrable (fun y : ℝ => B * (1/y)) MeasureTheory.volume c d :=
    (intervalIntegral.intervalIntegrable_one_div (fun y hy => by
      rw [Set.uIcc_of_le cd] at hy; exact (lt_of_lt_of_le c0 hy.1).ne') continuousOn_id).const_mul B
  have key := square_strip ε0.le c0.le cd (by linarith) cF pos ci inner
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos c0 d0, Real.log_div d0.ne' c0.ne'] at key
  have lc : log c = log (800/b) / 2 + log e / 2 := by
    rw [hc, Real.log_sqrt (by positivity), show 800 * e / b = 800/b * e by ring, Real.log_mul (by positivity) e0.ne']; ring
  refine le_trans (le_of_eq ?_) key
  rw [lc, one_div, Real.log_inv, hB]
  field_simp
  ring
end FluxWitnessP9c
