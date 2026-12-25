import SeriesBound
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-! Every twice continuously differentiable profile on `[0, L]` is an absolutely convergent cosine
series. So the main theorem applies to any such starting profile, given only as a function.

No condition at the ends is needed: the coefficients still decay like `1/m²`. -/

set_option autoImplicit false

namespace FluxWitnessP4
open heat_1d.FiniteGrid heat_grid_bridge heat_reference FluxWitnessP3
open FluxWitnessP2 (dec Fin64)
open MeasureTheory intervalIntegral Set

/-- `∫ f(x) cos(m π x / L) dx` over `[0, L]`. -/
noncomputable def cosIntegral (f : ℝ → ℝ) (L : ℝ) (m : Nat) : ℝ :=
  ∫ x in (0:ℝ)..L, f x * Real.cos (waveK L m * x)

/-- The cosine coefficients of `f` on `[0, L]`. -/
noncomputable def cosCoeff (f : ℝ → ℝ) (L : ℝ) (m : Nat) : ℝ :=
  2 / L * cosIntegral f L m - if m = 0 then 1 / L * cosIntegral f L 0 else 0

/-- Two integrations by parts. -/
theorem cosIntegral_parts (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L : ℝ) (hL : 0 < L) (m : Nat)
    (hm : 0 < m) : cosIntegral f L m =
      1 / (waveK L m)^2 * (deriv f L * Real.cos (waveK L m * L) - deriv f 0 -
        ∫ x in (0:ℝ)..L, deriv (deriv f) x * Real.cos (waveK L m * x)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = waveK L m := ⟨_, rfl⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have k0 : 0 < k := by
    rw [hk]
    unfold waveK
    positivity
  have kL : Real.sin (k * L) = 0 := by
    rw [hk, show waveK L m * L = m * Real.pi from div_mul_cancel₀ _ hL.ne', Real.sin_nat_mul_pi]
  have d1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1) (f := f)).mp (by rw [one_add_one_eq_two]; exact hf)
    exact h.2.2
  have c2 : Continuous (deriv (deriv f)) := by
    have h := (contDiff_one_iff_deriv.mp d1)
    exact h.2
  have hd1 (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (hf.differentiable (by norm_num) x).hasDerivAt
  have hd2 (x : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    (d1.differentiable (by norm_num) x).hasDerivAt
  have hs (x : ℝ) : HasDerivAt (fun x => Real.sin (k * x) / k) (Real.cos (k * x)) x := by
    have h := ((hasDerivAt_id' x).const_mul k).sin.div_const k
    exact h.congr_deriv (by field_simp)
  have hc (x : ℝ) : HasDerivAt (fun x => -Real.cos (k * x) / k) (Real.sin (k * x)) x := by
    have h := ((hasDerivAt_id' x).const_mul k).cos.fun_neg.div_const k
    exact h.congr_deriv (by field_simp)
  have ccos : Continuous fun x : ℝ => Real.cos (k * x) := by fun_prop
  have csin : Continuous fun x : ℝ => Real.sin (k * x) := by fun_prop
  have p1 := integral_mul_deriv_eq_deriv_mul (a := 0) (b := L) (fun x _ => hd1 x) (fun x _ => hs x)
    (d1.continuous.intervalIntegrable _ _) (ccos.intervalIntegrable _ _)
  have p2 := integral_mul_deriv_eq_deriv_mul (a := 0) (b := L) (fun x _ => hd2 x) (fun x _ => hc x)
    (c2.intervalIntegrable _ _) (csin.intervalIntegrable _ _)
  have e1 : (∫ x in (0:ℝ)..L, deriv f x * (Real.sin (k * x) / k)) =
      1/k * ∫ x in (0:ℝ)..L, deriv f x * Real.sin (k * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun x _ => by ring
  have e2 : (∫ x in (0:ℝ)..L, deriv (deriv f) x * (-Real.cos (k * x) / k)) =
      -(1/k) * ∫ x in (0:ℝ)..L, deriv (deriv f) x * Real.cos (k * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun x _ => by ring
  rw [e1, kL, p2, e2] at p1
  unfold cosIntegral
  rw [← hk, p1, mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp
  ring

/-- The coefficients decay like `1/m²`. -/
theorem cosCoeff_summable (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L : ℝ) (hL : 0 < L) :
    Summable fun m => |cosCoeff f L m| := by
  have d1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1) (f := f)).mp (by rw [one_add_one_eq_two]; exact hf)
    exact h.2.2
  have c2 : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp d1).2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    c2.continuousOn
  obtain ⟨C, hC⟩ : ∃ C, C = |deriv f L| + |deriv f 0| + B * L := ⟨_, rfl⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hL.le⟩)
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have bound (m : Nat) (hm : 0 < m) :
      |cosCoeff f L m| ≤ 2 / L * (L^2 / Real.pi^2 * C) * (1 / (m:ℝ)^2) := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hI : ‖∫ x in (0:ℝ)..L, deriv (deriv f) x * Real.cos (waveK L m * x)‖ ≤
        B * |L - 0| := by
      refine norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le hL.le] at hx
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).trans (hB x ⟨hx.1.le, hx.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL] at hI
    have hin : |deriv f L * Real.cos (waveK L m * L) - deriv f 0 -
        ∫ x in (0:ℝ)..L, deriv (deriv f) x * Real.cos (waveK L m * x)| ≤ C := by
      have h1 := abs_sub (deriv f L * Real.cos (waveK L m * L) - deriv f 0)
        (∫ x in (0:ℝ)..L, deriv (deriv f) x * Real.cos (waveK L m * x))
      have h2 := abs_sub (deriv f L * Real.cos (waveK L m * L)) (deriv f 0)
      have h3 : |deriv f L * Real.cos (waveK L m * L)| ≤ |deriv f L| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      rw [hC]
      linarith
    unfold cosCoeff
    rw [ite_eq_right hm.ne', sub_zero, cosIntegral_parts f hf L hL m hm, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 2 / L),
      abs_of_nonneg (by positivity : 0 ≤ 1 / (waveK L m)^2)]
    have hk : 1 / (waveK L m)^2 = L^2 / Real.pi^2 * (1 / (m:ℝ)^2) := by
      unfold waveK
      field_simp
    rw [hk]
    have := mul_le_mul_of_nonneg_left hin
      (by positivity : 0 ≤ 2 / L * (L^2 / Real.pi^2 * (1 / (m:ℝ)^2)))
    calc _ = 2 / L * (L^2 / Real.pi^2 * (1 / (m:ℝ)^2)) *
          |deriv f L * Real.cos (waveK L m * L) - deriv f 0 -
            ∫ x in (0:ℝ)..L, deriv (deriv f) x * Real.cos (waveK L m * x)| := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hs : Summable fun m : Nat => 2 / L * (L^2 / Real.pi^2 * C) * (1 / (m:ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => bound (m+1) (Nat.succ_pos m))
    ((summable_nat_add_iff 1).mpr hs)

/-- The Fourier coefficient of the even extension of `f`, as a real cosine integral. -/
theorem even_coefficient (f : ℝ → ℝ) (hf : Continuous f) (L : ℝ) (hL : 0 < L) (n : ℤ) :
    ∫ x in (-L)..L, Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * x / (2 * L : ℝ)) •
      ((f |x| : ℝ) : ℂ) = ((2 * cosIntegral f L n.natAbs : ℝ) : ℂ) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun x : ℝ =>
    Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * x / (2 * L : ℝ)) • ((f |x| : ℝ) : ℂ) :=
      ⟨_, rfl⟩
  have cg : Continuous g := by
    rw [hg]
    fun_prop
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have split := integral_add_adjacent_intervals (cg.intervalIntegrable (μ := volume) (-L) 0)
    (cg.intervalIntegrable (μ := volume) 0 L)
  have flip : (∫ x in (-L)..0, g x) = ∫ x in (0:ℝ)..L, g (-x) := by
    rw [integral_comp_neg]
    simp
  have natcos (x : ℝ) : Real.cos (waveK L n.natAbs * x) = Real.cos (n * Real.pi * x / L) := by
    have h : ((n.natAbs : ℕ) : ℝ) = |(n:ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    unfold waveK
    rw [h]
    rcases abs_choice (n:ℝ) with h1 | h1
    · rw [h1]
      congr 1
      ring
    · rw [h1, ← Real.cos_neg]
      congr 1
      ring
  have pair (x : ℝ) (hx : 0 ≤ x) : g (-x) + g x =
      ((2 * (f x * Real.cos (waveK L n.natAbs * x)) : ℝ) : ℂ) := by
    rw [hg, natcos]
    simp only [abs_neg, abs_of_nonneg hx, smul_eq_mul]
    have e1 : (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * ((-x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) =
        ((n * Real.pi * x / L : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp
    have e2 : (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((2 * L : ℝ) : ℂ)) =
        -((n * Real.pi * x / L : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [e1, e2, ← add_mul]
    have h2 := Complex.two_cos ((n * Real.pi * x / L : ℝ) : ℂ)
    rw [← h2]
    push_cast
    ring
  have key : (∫ x in (-L)..L, g x) = ((2 * cosIntegral f L n.natAbs : ℝ) : ℂ) := by
    have cg' : Continuous fun x => g (-x) := cg.comp continuous_neg
    have join : (∫ x in (0:ℝ)..L, g (-x)) + (∫ x in (0:ℝ)..L, g x) =
        ∫ x in (0:ℝ)..L, (g (-x) + g x) :=
      (integral_add (cg'.intervalIntegrable (μ := volume) 0 L)
        (cg.intervalIntegrable (μ := volume) 0 L)).symm
    rw [← split, flip, join]
    unfold cosIntegral
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hL.le] at hx
    exact pair x hx.1
  rw [← key, hg]

/-- **A twice continuously differentiable function equals its cosine series on `[0, L]`.** -/
theorem cosCoeff_hasSum (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L : ℝ) (hL : 0 < L) (x : ℝ)
    (h0 : 0 ≤ x) (h1 : x ≤ L) :
    HasSum (fun m => cosCoeff f L m * Real.cos (waveK L m * x)) (f x) := by
  have : Fact (0 < 2 * L) := ⟨by linarith⟩
  have e2L : -L + 2 * L = L := by ring
  let g : ℝ → ℂ := fun x => ((f |x| : ℝ) : ℂ)
  have cg : Continuous g := by
    have := hf.continuous
    fun_prop
  have per : g (-L) = g (-L + 2 * L) := by
    rw [e2L]
    simp [g]
  let F : C(AddCircle (2 * L), ℂ) :=
    ⟨AddCircle.liftIco (2 * L) (-L) g, AddCircle.liftIco_continuous per cg.continuousOn⟩
  have Fval (y : ℝ) (hy0 : -L ≤ y) (hy1 : y ≤ L) : F (y : AddCircle (2 * L)) = g y := by
    rcases lt_or_eq_of_le hy1 with h | h
    · change AddCircle.liftIco (2 * L) (-L) g (y : AddCircle (2 * L)) = g y
      exact AddCircle.liftIco_coe_apply (by rw [e2L]; exact ⟨hy0, h⟩)
    · have h2 : ((y : ℝ) : AddCircle (2 * L)) = ((-L : ℝ) : AddCircle (2 * L)) := by
        rw [h]
        have := AddCircle.coe_add_period (2 * L) (-L)
        rw [e2L] at this
        exact this
      rw [h2]
      have h3 : F ((-L : ℝ) : AddCircle (2 * L)) = g (-L) := by
        change AddCircle.liftIco (2 * L) (-L) g ((-L : ℝ) : AddCircle (2 * L)) = g (-L)
        exact AddCircle.liftIco_coe_apply (by rw [e2L]; exact ⟨le_rfl, by linarith⟩)
      rw [h3, per, e2L, h]
  have coeff (n : ℤ) : fourierCoeff F n = ((1 / L * cosIntegral f L n.natAbs : ℝ) : ℂ) := by
    rw [fourierCoeff_eq_intervalIntegral F n (-L), e2L]
    have h2 : (∫ y in (-L)..L, fourier (T := 2 * L) (-n) (y : AddCircle (2 * L)) •
        F (y : AddCircle (2 * L))) = ((2 * cosIntegral f L n.natAbs : ℝ) : ℂ) := by
      rw [← even_coefficient f hf.continuous L hL n]
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      rw [Fval y hy.1 hy.2, fourier_coe_apply]
    rw [h2, Complex.real_smul]
    push_cast
    field_simp
  -- summability over the integers
  have sNat : Summable fun m : Nat => |1 / L * cosIntegral f L m| := by
    have h2 := cosCoeff_summable f hf L hL
    rw [← summable_nat_add_iff 1] at h2 ⊢
    refine (h2.mul_left (1/2)).congr fun m => ?_
    unfold cosCoeff
    rw [ite_eq_right (Nat.succ_ne_zero m), sub_zero, show 2 / L * cosIntegral f L (m+1) =
      2 * (1 / L * cosIntegral f L (m+1)) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have sC : Summable fun m : Nat => ((1 / L * cosIntegral f L m : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable (Summable.of_abs sNat)
  have sInt : Summable (fourierCoeff F) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine sC.congr fun m => ?_
      rw [coeff]
      simp
    · refine sC.congr fun m => ?_
      rw [coeff]
      simp
  have hx := has_pointwise_sum_fourier_series_of_summable sInt (x : AddCircle (2 * L))
  rw [Fval x (by linarith) h1] at hx
  have hnat := hx.nat_add_neg
  have zeroTerm := hasSum_ite_eq (0 : Nat) (((1 / L * cosIntegral f L 0 : ℝ)) : ℂ)
  have hdiff := hnat.sub zeroTerm
  have rhs : g x + fourierCoeff F 0 • fourier (T := 2 * L) 0 (x : AddCircle (2 * L)) -
      ((1 / L * cosIntegral f L 0 : ℝ) : ℂ) = ((f x : ℝ) : ℂ) := by
    rw [coeff, fourier_zero]
    simp [g, abs_of_nonneg h0]
  rw [rhs] at hdiff
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have terms (m : Nat) : (fourierCoeff F (m:ℤ) • fourier (T := 2 * L) (m:ℤ) (x : AddCircle (2 * L)) +
      fourierCoeff F (-(m:ℤ)) • fourier (T := 2 * L) (-(m:ℤ)) (x : AddCircle (2 * L))) -
        (if m = 0 then ((1 / L * cosIntegral f L 0 : ℝ) : ℂ) else 0) =
      ((cosCoeff f L m * Real.cos (waveK L m * x) : ℝ) : ℂ) := by
    rw [coeff, coeff, fourier_coe_apply, fourier_coe_apply, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [smul_eq_mul]
    have e1 : (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ) / ((2 * L : ℝ) : ℂ)) =
        ((waveK L m * x : ℝ) : ℂ) * Complex.I := by
      unfold waveK
      push_cast
      field_simp
    have e2 : (2 * Real.pi * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * (x : ℂ) / ((2 * L : ℝ) : ℂ)) =
        -((waveK L m * x : ℝ) : ℂ) * Complex.I := by
      unfold waveK
      push_cast
      field_simp
    rw [e1, e2, ← mul_add, ← Complex.two_cos, ← Complex.ofReal_cos]
    unfold cosCoeff
    split_ifs with hm
    · subst hm
      have : waveK L 0 = 0 := by simp [waveK]
      rw [this, zero_mul, Real.cos_zero]
      push_cast
      ring
    · push_cast
      ring
  simp only [terms] at hdiff
  exact Complex.hasSum_ofReal.mp hdiff

/-- **Error of the program for any twice continuously differentiable starting profile.** -/
theorem smooth_error {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat) (hK : (K:ℝ) ≤ 10^13)
    (p : Params d q) (st : ∀ j, j < K → Step d q (τ j)) (u : Array Float) (hs : u.size = n)
    (hfin : AllFinite n u) (hn : 0 < n) (D L T : ℝ) (hL : 0 < L) (hDT : 0 ≤ D * T)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (eps0 A : ℝ)
    (hinit : ∀ i : Fin n, |val u i - f (cell (L/n) i)| ≤ eps0)
    (hA : ∀ i : Fin n, |val u i| ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (run d q τ K u).size = n ∧ AllFinite n (run d q τ K u) ∧ ∀ i : Fin n,
      |val (run d q τ K u) i - cosineSeries (cosCoeff f L) D L (cell (L/n) i) T| ≤
        eps0 + ∑' m, |cosCoeff f L m| * |schemeFactor d q τ n K m - heatFactor D L T m| +
          13 * K * A / 2^53 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine series_error τ K hK p st u hs hfin hn D L T hL hDT (cosCoeff f L)
    (cosCoeff_summable f hf L hL) eps0 A (fun i => ?_) hA hA0 hA1
  have h0 : 0 ≤ cell (L/n) i := by
    unfold cell
    positivity
  have h1 : cell (L/n) i ≤ L := by
    have h2 : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    unfold cell
    rw [mul_div_assoc', div_le_iff₀ hn']
    nlinarith
  rw [cosineSeries_initial, (cosCoeff_hasSum f hf L hL _ h0 h1).tsum_eq]
  exact hinit i

end FluxWitnessP4
