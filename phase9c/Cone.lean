import Square

/-! The lowest frequency. Here the response of the wave equation itself sits, and it is positive. Most of it is taken away by the highest
frequency; what is left grows like the logarithm of `e/ρ`, with an explicit factor. -/
namespace FluxWitnessP9c
open Real

/-- Moving the pole by `τ` costs at most `|τ| / e²`. -/
theorem pole_shift {v w e : ℝ} (e0 : 0 < e) : poleRe v e - poleRe w e ≤ |v - w| / e^2 := by
  have p1 : 0 < v^2 + e^2 := by positivity
  have p2 : 0 < w^2 + e^2 := by positivity
  have h : poleRe v e - poleRe w e = (v - w) * ((e^2 - v*w) / ((v^2+e^2) * (w^2+e^2))) := by
    unfold poleRe; field_simp; ring
  have b : |(e^2 - v*w) / ((v^2+e^2) * (w^2+e^2))| ≤ 1/e^2 := by
    rw [abs_div, abs_of_pos (mul_pos p1 p2), div_le_div_iff₀ (mul_pos p1 p2) (by positivity)]
    have : |e^2 - v*w| ≤ e^2 + (v^2 + w^2)/2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v-w), sq_nonneg (v+w), sq_nonneg e]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg e), mul_nonneg (sq_nonneg v) (sq_nonneg w), mul_nonneg (sq_nonneg v) (sq_nonneg e),
      mul_nonneg (sq_nonneg w) (sq_nonneg e)]
  rw [h]
  calc _ ≤ |(v-w) * ((e^2 - v*w) / ((v^2+e^2) * (w^2+e^2)))| := le_abs_self _
    _ = |v-w| * |(e^2 - v*w) / ((v^2+e^2) * (w^2+e^2))| := abs_mul _ _
    _ ≤ |v-w| * (1/e^2) := mul_le_mul_of_nonneg_left b (abs_nonneg _)
    _ = _ := by ring

/-- The two lowest terms together, at one point. -/
theorem cone_point {c x y v v0 ρ e τ : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) (hv0 : c * (x^2 + y^2) ≤ v0) (hv : v0 ≤ v) (ρ0 : 0 < ρ) (ρe : ρ ≤ e)
    (hτ : |τ| ≤ ρ) : 1/(ρ+v) - poleRe (v-τ) e ≤
      (1/(ρ+v0) - 1/(e+v0)) + 3/(2*c^2) * ((√e/(√e^2 + 1^2*x^2)) * (√e/(√e^2 + 1^2*y^2))) + ρ/e^2 := by
  have e0 : 0 < e := lt_of_lt_of_le ρ0 ρe
  have w0 : 0 ≤ v0 := le_trans (by positivity) hv0
  have v00 : 0 ≤ v := w0.trans hv
  have s1 : poleRe v e - poleRe (v-τ) e ≤ ρ/e^2 := by
    refine (pole_shift e0).trans ?_
    rw [sub_sub_cancel]; gcongr
  have s2 : 1/(e+v) - poleRe v e ≤ e/(v^2+e^2) := by
    have h1 : 0 < e + v := by linarith
    have h2 : 0 < v^2 + e^2 := by positivity
    have : 1/(e+v) - poleRe v e = e * (e - v) / ((e+v) * (v^2+e^2)) := by unfold poleRe; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) h2]
    nlinarith [mul_nonneg (mul_nonneg e0.le v00) h2.le]
  have s3 : 1/(ρ+v) - 1/(e+v) ≤ 1/(ρ+v0) - 1/(e+v0) := by
    have a (t : ℝ) (ht : 0 ≤ t) : 1/(ρ+t) - 1/(e+t) = (e-ρ) / ((ρ+t) * (e+t)) := by
      have : 0 < ρ + t := by linarith
      have : 0 < e + t := by linarith
      field_simp; ring
    rw [a v v00, a v0 w0]
    have : 0 ≤ e - ρ := by linarith
    gcongr
  have s4 : e/(v^2+e^2) ≤ 3/(2*c^2) * ((√e/(√e^2 + 1^2*x^2)) * (√e/(√e^2 + 1^2*y^2))) := by
    have q : √e^2 = e := Real.sq_sqrt e0.le
    have : 3/(2*c^2) * ((√e/(√e^2 + 1^2*x^2)) * (√e/(√e^2 + 1^2*y^2))) = 3 * e / (2 * c^2 * ((e + x^2) * (e + y^2))) := by
      rw [show 3/(2*c^2) * ((√e/(√e^2 + 1^2*x^2)) * (√e/(√e^2 + 1^2*y^2))) = 3 * √e^2 / (2 * c^2 * ((√e^2 + x^2) * (√e^2 + y^2))) by
        have : 0 < √e := Real.sqrt_pos.mpr e0
        field_simp, q]
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have k : c^2 * (x^2+y^2)^2 ≤ v^2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hv0.trans hv) 2
    have c2 : c^2 ≤ 1 := by nlinarith
    have k2 : 2 * c^2 * ((e + x^2) * (e + y^2)) ≤ 3 * (v^2 + e^2) := by
      have : 2 * ((e + x^2) * (e + y^2)) ≤ 3 * ((x^2+y^2)^2 + e^2) := by
        nlinarith [sq_nonneg (x^2 - y^2), sq_nonneg (e - (x^2+y^2)), sq_nonneg (x^2), sq_nonneg (y^2)]
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg c), mul_le_mul_of_nonneg_right c2 (sq_nonneg e)]
    nlinarith [mul_le_mul_of_nonneg_left k2 e0.le]
  linarith

/-- The inner integral. -/
theorem cone_inner {ε p r t : ℝ} (ε0 : 0 < ε) (p0 : 0 < p) (r0 : 0 < r) (t0 : 0 < t) :
    ∫ x in (0:ℝ)..ε, (1/(r^2 + p^2*x^2) - 1/(t^2 + p^2*x^2)) ≤ π/(2*p) * (1/r - 1/t) + 1/(p^2*ε) := by
  have c (q : ℝ) (q0 : 0 < q) : IntervalIntegrable (fun x : ℝ => 1/(q^2 + p^2*x^2)) MeasureTheory.volume 0 ε :=
    (Continuous.div continuous_const (by fun_prop) fun x => by positivity).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (c r r0) (c t t0), integral_arctan p r 0 ε p0 r0, integral_arctan p t 0 ε p0 t0]
  simp only [mul_zero, zero_div, Real.arctan_zero, sub_zero]
  have h1 : arctan (p*ε/r) / (p*r) ≤ (π/2) / (p*r) := by gcongr; exact (Real.arctan_lt_pi_div_two _).le
  have h2 : (π/2 - 1/(p*ε/t)) / (p*t) ≤ arctan (p*ε/t) / (p*t) := by gcongr; exact arctan_lower (by positivity)
  have h3 : (π/2 - 1/(p*ε/t)) / (p*t) = (π/2)/(p*t) - 1/(p^2*ε) := by field_simp
  have h4 : π/(2*p) * (1/r - 1/t) = (π/2)/(p*r) - (π/2)/(p*t) := by field_simp
  linarith

/-- The outer integral. -/
theorem cone_outer {ε s ρ e : ℝ} (ε0 : 0 < ε) (s0 : 0 < s) (ρ0 : 0 < ρ) (ρe : ρ ≤ e) :
    ∫ y in (0:ℝ)..ε, (1/√(ρ + s^2*y^2) - 1/√(e + s^2*y^2)) ≤ log (e/ρ) / (2*s) := by
  have e0 : 0 < e := lt_of_lt_of_le ρ0 ρe
  have c (q : ℝ) (q0 : 0 < q) : IntervalIntegrable (fun y : ℝ => 1/√(q + s^2*y^2)) MeasureTheory.volume 0 ε :=
    (Continuous.div continuous_const (by fun_prop) fun x => by positivity).intervalIntegrable _ _
  have f (q : ℝ) (q0 : 0 < q) : ∫ y in (0:ℝ)..ε, 1/√(q + s^2*y^2) = (log (s*ε + √(q + s^2*ε^2)) - log (√q)) / s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => log (s*y + √(q + s^2*y^2)) / s) _ (c q q0)]
    · simp; ring
    · intro y _
      have p1 : 0 < q + s^2*y^2 := by positivity
      have p2 : 0 < √(q + s^2*y^2) := Real.sqrt_pos.mpr p1
      have p3 : s*y + √(q + s^2*y^2) ≠ 0 := by
        have : |s*y| < √(q + s^2*y^2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
        have := neg_abs_le (s*y)
        linarith
      have h1 : HasDerivAt (fun y => q + s^2*y^2) (s^2 * (2*y)) y := by
        simpa using ((hasDerivAt_pow 2 y).const_mul (s^2)).const_add q
      have h2 := (((hasDerivAt_id y).const_mul s).fun_add (h1.sqrt p1.ne')).log p3 |>.div_const s
      refine HasDerivAt.congr_deriv (f := fun y => log (s*y + √(q + s^2*y^2)) / s) h2 ?_
      change (s * 1 + s^2 * (2*y) / (2 * √(q + s^2*y^2))) / (s * y + √(q + s^2*y^2)) / s = _
      field_simp
      ring
  rw [intervalIntegral.integral_sub (c ρ ρ0) (c e e0), f ρ ρ0, f e e0]
  have m : log (s*ε + √(ρ + s^2*ε^2)) ≤ log (s*ε + √(e + s^2*ε^2)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have l1 : log √ρ = log ρ / 2 := Real.log_sqrt ρ0.le
  have l2 : log √e = log e / 2 := Real.log_sqrt e0.le
  rw [Real.log_div e0.ne' ρ0.ne', l1, l2, ← sub_div, div_le_div_iff₀ s0 (by positivity)]
  nlinarith

/-- `∫ √e / (e + x²) ≤ π/2`. -/
theorem cone_small {ε e : ℝ} (e0 : 0 < e) : ∫ x in (0:ℝ)..ε, √e/(√e^2 + 1^2*x^2) ≤ π/2 := by
  have h : ∫ x in (0:ℝ)..ε, √e/(√e^2 + 1^2*x^2) = √e * ∫ x in (0:ℝ)..ε, 1/(√e^2 + 1^2*x^2) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
  have q : 0 < √e := Real.sqrt_pos.mpr e0
  rw [h, integral_arctan 1 (√e) 0 ε one_pos q]
  simp only [mul_zero, zero_div, Real.arctan_zero, sub_zero, one_mul]
  rw [mul_div_cancel₀ _ q.ne']
  exact (Real.arctan_lt_pi_div_two _).le

theorem cont_pole {f : ℝ → ℝ → ℝ} (hf : Cont f) {e : ℝ} (e0 : e ≠ 0) :
    Cont (fun x y => poleRe (f x y) e) ∧ Cont (fun x y => poleIm (f x y) e) := by
  have h : ∀ p : ℝ × ℝ, (f p.1 p.2)^2 + e^2 ≠ 0 := fun p => by positivity
  exact ⟨Continuous.div hf ((hf.pow 2).add continuous_const) h, Continuous.div continuous_const ((hf.pow 2).add continuous_const) h⟩

/-- **The lowest frequency, with the part that the highest frequency takes away.** -/
theorem cone {ε p s c2 : ℝ} (ε0 : 0 < ε) (p0 : 0 < p) (s0 : 0 < s) (c20 : 0 ≤ c2) : ∃ C, ∀ (ρ e τ : ℝ) (v : ℝ → ℝ → ℝ), 0 < ρ → ρ ≤ e → |τ| ≤ ρ →
    ρ ≤ c2 * e^2 → Cont v → (∀ x y, 0 ≤ v x y) → (∀ x ∈ Set.Icc 0 ε, ∀ y ∈ Set.Icc 0 ε, p^2*x^2 + s^2*y^2 ≤ v x y) →
    square ε (fun x y => (ε-x)*(ε-y) * (1/(ρ + v x y) - poleRe (v x y - τ) e)) ≤ ε^2 * (π/(4*p*s)) * log (e/ρ) + C := by
  set c : ℝ := min (min (p^2) (s^2)) 1 with hc
  have c0 : 0 < c := by rw [hc]; positivity
  have c1 : c ≤ 1 := min_le_right _ _
  have cp : c ≤ p^2 := (min_le_left _ _).trans (min_le_left _ _)
  have cs : c ≤ s^2 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ε^2 * (1/p^2 + 3/(2*c^2) * (π/2)^2 + c2 * ε^2), fun ρ e τ v ρ0 ρe hτ hρ hv v0 low => ?_⟩
  have e0 : 0 < e := lt_of_lt_of_le ρ0 ρe
  have q0 : 0 < √e := Real.sqrt_pos.mpr e0
  let A : ℝ → ℝ → ℝ := fun x y => 1/(ρ + (p^2*x^2 + s^2*y^2)) - 1/(e + (p^2*x^2 + s^2*y^2))
  let g : ℝ → ℝ := fun x => √e/(√e^2 + 1^2*x^2)
  have cg : Continuous g := Continuous.div continuous_const (by fun_prop) fun x => by positivity
  have cA : Cont A := by
    refine Continuous.sub (Continuous.div continuous_const (by fun_prop) fun x => ?_) (Continuous.div continuous_const (by fun_prop) fun x => ?_)
    all_goals positivity
  have cB : Cont fun x y => 3/(2*c^2) * (g x * g y) :=
    continuous_const.mul ((cg.comp continuous_fst).mul (cg.comp continuous_snd))
  have cAB : Cont fun x y => A x y + 3/(2*c^2) * (g x * g y) := Continuous.add cA cB
  have cK : Cont fun _ _ => c2 := continuous_const
  have cABK : Cont fun x y => A x y + 3/(2*c^2) * (g x * g y) + c2 := Continuous.add cAB cK
  have cF : Cont fun x y => (ε-x)*(ε-y) * (1/(ρ + v x y) - poleRe (v x y - τ) e) := by
    refine Continuous.mul (by fun_prop) (Continuous.sub (Continuous.div continuous_const (continuous_const.add hv) fun x => ?_) ?_)
    · have := v0 x.1 x.2
      positivity
    · exact (cont_pole (f := fun x y => v x y - τ) (Continuous.sub hv continuous_const) e0.ne').1
  have pt : ∀ x ∈ Set.Icc 0 ε, ∀ y ∈ Set.Icc 0 ε, (ε-x)*(ε-y) * (1/(ρ + v x y) - poleRe (v x y - τ) e) ≤
      ε^2 * (A x y + 3/(2*c^2) * (g x * g y) + c2) := by
    intro x hx y hy
    have h := cone_point (x := x) (y := y) c0 c1 (v0 := p^2*x^2 + s^2*y^2)
      (by nlinarith [mul_le_mul_of_nonneg_right cp (sq_nonneg x), mul_le_mul_of_nonneg_right cs (sq_nonneg y)]) (low x hx y hy) ρ0 ρe hτ
    have h2 : ρ/e^2 ≤ c2 := by rw [div_le_iff₀ (by positivity)]; exact hρ
    have A0 : 0 ≤ A x y := by
      have : 1/(e + (p^2*x^2 + s^2*y^2)) ≤ 1/(ρ + (p^2*x^2 + s^2*y^2)) := by gcongr
      exact sub_nonneg.mpr this
    have m0 : 0 ≤ A x y + 3/(2*c^2) * (g x * g y) + c2 := by
      have : 0 ≤ g x := by positivity
      have : 0 ≤ g y := by positivity
      positivity
    have l0 : 0 ≤ (ε-x)*(ε-y) := mul_nonneg (by linarith [hx.2]) (by linarith [hy.2])
    have l1 : (ε-x)*(ε-y) ≤ ε^2 := by nlinarith [hx.1, hy.1, hx.2, hy.2]
    calc _ ≤ (ε-x)*(ε-y) * (A x y + 3/(2*c^2) * (g x * g y) + c2) := mul_le_mul_of_nonneg_left (by simp only [A, g]; linarith) l0
      _ ≤ _ := mul_le_mul_of_nonneg_right l1 m0
  have J : square ε A ≤ π/(4*p*s) * log (e/ρ) + 1/p^2 := by
    have r1 (y : ℝ) : 0 < ρ + s^2*y^2 := by positivity
    have r2 (y : ℝ) : 0 < e + s^2*y^2 := by positivity
    have cI (q : ℝ) (q0 : 0 < q) : Continuous fun y : ℝ => 1/√(q + s^2*y^2) :=
      Continuous.div continuous_const (by fun_prop) fun x => by positivity
    calc square ε A ≤ ∫ y in (0:ℝ)..ε, (π/(2*p) * (1/√(ρ + s^2*y^2) - 1/√(e + s^2*y^2)) + 1/(p^2*ε)) := by
          refine intervalIntegral.integral_mono_on ε0.le ((cA.inner 0 ε).intervalIntegrable _ _)
            ((((cI ρ ρ0).sub (cI e e0)).const_mul _ |>.add continuous_const).intervalIntegrable _ _) fun y _ => ?_
          have h := cone_inner ε0 p0 (Real.sqrt_pos.mpr (r1 y)) (Real.sqrt_pos.mpr (r2 y))
          rw [Real.sq_sqrt (r1 y).le, Real.sq_sqrt (r2 y).le] at h
          refine le_trans (le_of_eq ?_) h
          congr 1; funext x; simp only [A]; ring_nf
      _ = π/(2*p) * (∫ y in (0:ℝ)..ε, (1/√(ρ + s^2*y^2) - 1/√(e + s^2*y^2))) + 1/p^2 := by
          rw [intervalIntegral.integral_add ((((cI ρ ρ0).fun_sub (cI e e0)).const_mul _).intervalIntegrable _ _) (by simp),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          field_simp
      _ ≤ π/(2*p) * (log (e/ρ) / (2*s)) + 1/p^2 := by have := cone_outer ε0 s0 ρ0 ρe; gcongr
      _ = _ := by field_simp; ring
  have G : (∫ x in (0:ℝ)..ε, g x) * (∫ y in (0:ℝ)..ε, g y) ≤ (π/2)^2 := by
    have h := cone_small (ε := ε) e0
    have h0 : 0 ≤ ∫ x in (0:ℝ)..ε, g x := intervalIntegral.integral_nonneg ε0.le fun x _ => by positivity
    rw [sq]; exact mul_le_mul h h h0 (by positivity)
  calc _ ≤ square ε (fun x y => ε^2 * (A x y + 3/(2*c^2) * (g x * g y) + c2)) := square_mono ε0.le cF (by exact Continuous.fun_mul continuous_const cABK) pt
    _ = ε^2 * (square ε A + 3/(2*c^2) * ((∫ x in (0:ℝ)..ε, g x) * (∫ y in (0:ℝ)..ε, g y)) + c2 * ε^2) := by
        rw [square_mul, square_add cAB cK, square_add cA cB, square_mul, square_prod, square_const]
    _ ≤ ε^2 * ((π/(4*p*s) * log (e/ρ) + 1/p^2) + 3/(2*c^2) * (π/2)^2 + c2 * ε^2) := by gcongr
    _ = _ := by ring
end FluxWitnessP9c
