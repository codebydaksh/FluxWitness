import SlowWaves

/-! The response added up against a Gaussian at one corner, for late times.

At `(0, 0)` the limit is `1/(2 ε)`. At the other three corners it is an oscillation with two halves, each a product of two numbers `half`. -/
namespace FluxWitnessP10
open FluxWitnessP9b FluxWitnessP9c Filter Topology MeasureTheory Complex

noncomputable def gau (b : ℂ) : ℂ := (Real.pi / b) ^ (1/2:ℂ)

theorem gau_eq {b : ℂ} (hb : 0 < b.re) : ∫ x : ℝ, cexp (-b * (x:ℂ)^2) = gau b := integral_gaussian_complex hb

theorem gau_sq (b : ℂ) : gau b ^ 2 = Real.pi / b := by
  rw [gau, ← cpow_nat_mul]; norm_num

theorem ne_of_re {b : ℂ} (hb : 0 < b.re) : b ≠ 0 := fun h => by simp [h] at hb

theorem gau_ne {b : ℂ} (hb : 0 < b.re) : gau b ≠ 0 := by
  have := gau_sq b
  intro h
  rw [h] at this
  have p : (Real.pi:ℂ) / b ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (ne_of_re hb)
  exact p (by rw [← this]; norm_num)

theorem gau_conj {b : ℂ} (hb : 0 < b.re) : gau (starRingEnd ℂ b) = starRingEnd ℂ (gau b) := by
  have p : 0 < ((Real.pi:ℂ) / b).re := by
    have : 0 < normSq b := normSq_pos.mpr (ne_of_re hb)
    rw [div_eq_mul_inv, re_ofReal_mul, inv_re]
    have := Real.pi_pos
    positivity
  have h : ((Real.pi:ℂ) / b).arg ≠ Real.pi := by
    intro h
    have := (arg_eq_pi_iff.mp h).1
    linarith
  have := cpow_conj ((Real.pi:ℂ)/b) (1/2) h
  rw [show starRingEnd ℂ (1/2:ℂ) = 1/2 by rw [map_div₀, map_one, map_ofNat]] at this
  rw [gau, gau, show (Real.pi:ℂ) / starRingEnd ℂ b = starRingEnd ℂ (Real.pi / b) by simp, this, conj_conj]

/-- One factor of the limit at a corner. -/
noncomputable def half (c : ℂ) (κ : ℝ) : ℂ := gau (1/(4*c) + κ*I) / size c

theorem half_re {c : ℂ} (hc : 0 < c.re) (κ : ℝ) : 0 < (1/(4*c) + κ*I).re := by
  have := rate_re hc
  simpa using this

theorem half_sq {c : ℂ} (hc : 0 < c.re) (κ : ℝ) : half c κ ^ 2 = 1 / (1 + 4*κ*I*c) := by
  have c0 := ne_of_re hc
  have b0 := ne_of_re (half_re hc κ)
  have p : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have e : 1 + 4*κ*I*c = 4*c * (1/(4*c) + κ*I) := by field_simp
  rw [half, div_pow, gau_sq, show size c = gau (1/(4*c)) from rfl, gau_sq, e]
  generalize (1/(4*c) + κ*I) = b at b0
  field_simp

theorem half_norm {c : ℂ} (hc : 0 < c.re) (κ : ℝ) : ‖half c κ‖^2 * ‖1 + 4*κ*I*c‖ = 1 := by
  have h : (1 + 4*κ*I*c) ≠ 0 := by
    have : (4*c * (1/(4*c) + κ*I)) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_re hc)) (ne_of_re (half_re hc κ))
    have c0 := ne_of_re hc
    convert this using 1; field_simp
  rw [← norm_pow, half_sq hc, norm_div, norm_one, one_div, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem mu_re (c : ℂ) (κ : ℝ) : (1 + 4*κ*I*c).re = 1 - 4*κ*c.im := by
  have : 1 + 4*κ*I*c = 1 + ((4*κ : ℝ):ℂ) * (I*c) := by push_cast; ring
  rw [this, add_re, re_ofReal_mul]; simp; ring
theorem mu_im (c : ℂ) (κ : ℝ) : (1 + 4*κ*I*c).im = 4*κ*c.re := by
  have : 1 + 4*κ*I*c = 1 + ((4*κ : ℝ):ℂ) * (I*c) := by push_cast; ring
  rw [this, add_im, im_ofReal_mul]; simp

theorem half_le_one {c : ℂ} (hc : 0 < c.re) {κ : ℝ} (h : 1 ≤ |1 - 4*κ*c.im|) : ‖half c κ‖ ≤ 1 := by
  have n := half_norm hc κ
  have l : 1 ≤ ‖1 + 4*κ*I*c‖ := by rw [← mu_re] at h; exact h.trans (abs_re_le_norm _)
  have : ‖half c κ‖^2 ≤ 1 := by nlinarith [sq_nonneg ‖half c κ‖]
  nlinarith [norm_nonneg (half c κ)]

theorem half_conj {c : ℂ} (hc : 0 < c.re) (κ : ℝ) : half (starRingEnd ℂ c) (-κ) = starRingEnd ℂ (half c κ) := by
  have h1 := gau_conj (half_re hc κ)
  have h2 := gau_conj (rate_re hc)
  have e1 : starRingEnd ℂ (1/(4*c) + κ*I) = 1/(4*starRingEnd ℂ c) + ((-κ:ℝ):ℂ)*I := by simp [map_ofNat]
  have e2 : starRingEnd ℂ (1/(4*c)) = 1/(4*starRingEnd ℂ c) := by simp [map_ofNat]
  rw [e1] at h1
  rw [e2] at h2
  change gau _ / gau _ = starRingEnd ℂ (gau _ / gau _)
  rw [map_div₀, h1, h2]

/-- The limit at a corner. -/
noncomputable def corner (Θ σ τ : ℝ) (c d : ℂ) (k : ℕ) : ℂ :=
  (cexp ((((k:ℝ)+1) * Θ : ℝ) * I) * (half c (σ/(2 * Real.sin Θ)) * half d (τ/(2 * Real.sin Θ))) -
    cexp (-(((k:ℝ)+1) * Θ : ℝ) * I) * (half c (-(σ/(2 * Real.sin Θ))) * half d (-(τ/(2 * Real.sin Θ))))) / (2 * I * Real.sin Θ)

theorem freq_norm (c : ℂ) (t : ℝ) : ‖freq c t‖ = Real.exp (-(1/(4*c)).re * t^2) := by
  rw [freq, norm_exp]
  congr 1
  rw [← ofReal_pow, re_mul_ofReal, neg_re]

theorem freq_cont (c : ℂ) : Continuous (freq c) := by unfold freq; fun_prop

theorem freq_turn (c : ℂ) (κ t : ℝ) : freq c t * cexp (-(κ * t^2 : ℝ) * I) = cexp (-(1/(4*c) + κ*I) * (t:ℂ)^2) := by
  rw [freq, ← Complex.exp_add]; congr 1; push_cast; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b α β Θ σ τ : ℝ}

theorem turned_integrable {c : ℂ} (hc : 0 < c.re) (κ : ℝ) : Integrable fun t : ℝ => freq c t * cexp (-(κ * t^2 : ℝ) * I) := by
  simp_rw [freq_turn]; exact integrable_cexp_neg_mul_sq (half_re hc κ)

theorem corner_integral {c d : ℂ} (hc : 0 < c.re) (hd : 0 < d.re) (s0 : 0 < Real.sin Θ) (k : ℕ) :
    ∫ p : ℝ × ℝ, (freq c p.1 * freq d p.2) * ((Real.sin ((k+1) * Θ - (σ * (p.1^2/2) + τ * (p.2^2/2)) / Real.sin Θ) / Real.sin Θ : ℝ) : ℂ) =
      size c * size d * corner Θ σ τ c d k := by
  set κ := σ/(2 * Real.sin Θ) with hκ
  set l := τ/(2 * Real.sin Θ) with hl
  have sc : (Real.sin Θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr s0.ne'
  have pt (p : ℝ × ℝ) : (freq c p.1 * freq d p.2) * ((Real.sin ((k+1) * Θ - (σ * (p.1^2/2) + τ * (p.2^2/2)) / Real.sin Θ) / Real.sin Θ : ℝ) : ℂ) =
      (cexp ((((k:ℝ)+1) * Θ : ℝ) * I) / (2 * I * Real.sin Θ)) * ((freq c p.1 * cexp (-(κ * p.1^2 : ℝ) * I)) * (freq d p.2 * cexp (-(l * p.2^2 : ℝ) * I))) -
      (cexp (-(((k:ℝ)+1) * Θ : ℝ) * I) / (2 * I * Real.sin Θ)) * ((freq c p.1 * cexp (-((-κ) * p.1^2 : ℝ) * I)) * (freq d p.2 * cexp (-((-l) * p.2^2 : ℝ) * I))) := by
    have e : (k+1) * Θ - (σ * (p.1^2/2) + τ * (p.2^2/2)) / Real.sin Θ = (k+1) * Θ - κ * p.1^2 - l * p.2^2 := by
      rw [hκ, hl]; field_simp; ring
    have e1 : cexp ((((k:ℝ)+1) * Θ - κ * p.1^2 - l * p.2^2 : ℝ) * I) =
        cexp ((((k:ℝ)+1) * Θ : ℝ) * I) * cexp (-(κ * p.1^2 : ℝ) * I) * cexp (-(l * p.2^2 : ℝ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cexp (-(((k:ℝ)+1) * Θ - κ * p.1^2 - l * p.2^2 : ℝ) * I) =
        cexp (-(((k:ℝ)+1) * Θ : ℝ) * I) * cexp (-((-κ) * p.1^2 : ℝ) * I) * cexp (-((-l) * p.2^2 : ℝ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e, ofReal_div, ofReal_sin, Complex.sin, e1, e2]
    have i2 : (I:ℂ)^2 = -1 := I_sq
    generalize cexp ((((k:ℝ)+1) * Θ : ℝ) * I) = X, cexp (-(((k:ℝ)+1) * Θ : ℝ) * I) = Y, cexp (-(κ * p.1^2 : ℝ) * I) = x1,
      cexp (-(l * p.2^2 : ℝ) * I) = x2, cexp (-((-κ) * p.1^2 : ℝ) * I) = y1, cexp (-((-l) * p.2^2 : ℝ) * I) = y2
    field_simp
    linear_combination freq c p.1 * freq d p.2 * (Y * y1 * y2 - X * x1 * x2) * i2
  have F (κ : ℝ) {c : ℂ} (hc : 0 < c.re) : ∫ t : ℝ, freq c t * cexp (-(κ * t^2 : ℝ) * I) = size c * half c κ := by
    simp_rw [freq_turn]; rw [gau_eq (half_re hc κ), half, mul_div_cancel₀ _ (size_ne hc)]
  have pi (κ l : ℝ) : ∫ p : ℝ × ℝ, (freq c p.1 * cexp (-(κ * p.1^2 : ℝ) * I)) * (freq d p.2 * cexp (-(l * p.2^2 : ℝ) * I)) =
      (size c * half c κ) * (size d * half d l) := by
    rw [Measure.volume_eq_prod, integral_prod_mul (fun t : ℝ => freq c t * cexp (-(κ * t^2 : ℝ) * I)) (fun t : ℝ => freq d t * cexp (-(l * t^2 : ℝ) * I)), F κ hc, F l hd]
  have ii (κ l : ℝ) : Integrable fun p : ℝ × ℝ => (freq c p.1 * cexp (-(κ * p.1^2 : ℝ) * I)) * (freq d p.2 * cexp (-(l * p.2^2 : ℝ) * I)) :=
    (turned_integrable hc κ).mul_prod (turned_integrable hd l)
  simp_rw [pt]
  rw [integral_sub ((ii _ _).const_mul _) ((ii _ _).const_mul _), integral_const_mul, integral_const_mul, pi, pi, corner]
  ring

/-- **The response at a corner** tends to the oscillation `corner`. -/
theorem corner_sum (w : ι → ℝ) {i j : ι} (hij : i ≠ j) (a0 : 0 < w i) (b0 : 0 < w j) (ab : w i + w j ≤ 1) {c d : ℂ} (hc : 0 < c.re) (hd : 0 < d.re)
    (hα : α = 0 ∨ α = Real.pi) (hβ : β = 0 ∨ β = Real.pi) (H : IsCorner (w i) (w j) α β Θ σ τ) :
    Tendsto (fun k : ℕ => gsum w i j k (√(w i * (k+1))) (√(w j * (k+1))) c d α β - corner Θ σ τ c d k) atTop (𝓝 0) := by
  have s0 : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi H.pos H.lt
  have sz : size c * size d ≠ 0 := mul_ne_zero (size_ne hc) (size_ne hd)
  set u := (1/(4*c)).re
  set v := (1/(4*d)).re
  have u0 : 0 < u := rate_re hc
  have v0 : 0 < v := rate_re hd
  set A := 3 / Real.sin Θ
  set B := 2 / Real.sin Θ^2
  have wc (k : ℕ) : Continuous fun p : ℝ × ℝ => wave (symbol (w i) (w j) (p.1 / √(w i * (k+1)) + α) (p.2 / √(w j * (k+1)) + β)) k := by
    refine (wave_continuous k).comp ?_
    unfold symbol; fun_prop
  have sm (h : ℝ) : |Real.sin h / Real.sin Θ| ≤ 1 / Real.sin Θ := by
    rw [abs_div, abs_of_pos s0]; gcongr; exact Real.abs_sin_le_one h
  have fc := freq_cont c
  have fd := freq_cont d
  have dom : Integrable fun p : ℝ × ℝ => A * (Real.exp (-u * p.1^2) * Real.exp (-v * p.2^2)) +
      B * ((p.1^2 * Real.exp (-u * p.1^2)) * Real.exp (-v * p.2^2)) + B * (Real.exp (-u * p.1^2) * (p.2^2 * Real.exp (-v * p.2^2))) := by
    have p0 {u : ℝ} (u0 : 0 < u) : Integrable fun t : ℝ => Real.exp (-u * t^2) := by simpa using gauss_pow u0 0
    exact ((((p0 u0).mul_prod (p0 v0)).const_mul A).add (((gauss_pow u0 2).mul_prod (p0 v0)).const_mul B)).add (((p0 u0).mul_prod (gauss_pow v0 2)).const_mul B)
  have L : Tendsto (fun k : ℕ => ∫ p : ℝ × ℝ, (freq c p.1 * freq d p.2) *
      ((wave (symbol (w i) (w j) (p.1 / √(w i * (k+1)) + α) (p.2 / √(w j * (k+1)) + β)) k -
        Real.sin ((k+1) * Θ - (σ * (p.1^2/2) + τ * (p.2^2/2)) / Real.sin Θ) / Real.sin Θ : ℝ) : ℂ)) atTop (𝓝 (∫ p : ℝ × ℝ, (0:ℂ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k => ?_) dom (fun k => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · have := wc k
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, norm_mul, freq_norm, freq_norm, norm_real, Real.norm_eq_abs]
      have b1 := corner_bound a0 b0 ab H p.1 p.2 k
      have b2 := sm ((k+1) * Θ - (σ * (p.1^2/2) + τ * (p.2^2/2)) / Real.sin Θ)
      have b3 := (abs_sub _ _).trans (add_le_add b1 b2)
      calc _ ≤ Real.exp (-u * p.1^2) * Real.exp (-v * p.2^2) * (2 / Real.sin Θ + 2 * (p.1^2 + p.2^2) / Real.sin Θ^2 + 1 / Real.sin Θ) := by gcongr
        _ = _ := by simp only [A, B]; ring
    · have := (corner_limit a0 b0 ab H p.1 p.2).ofReal
      have := this.const_mul (freq c p.1 * freq d p.2)
      rw [ofReal_zero, mul_zero] at this
      exact this
  rw [integral_zero] at L
  have := L.const_mul (size c * size d)⁻¹
  rw [mul_zero] at this
  refine this.congr fun k => ?_
  have G := gsum_eq w hij k (√(w i * (k+1))) (√(w j * (k+1))) hc hd hα hβ
  have K := corner_integral (σ := σ) (τ := τ) hc hd s0 k
  have fi : Integrable fun p : ℝ × ℝ => freq c p.1 * freq d p.2 := (freq_integrable hc).mul_prod (freq_integrable hd)
  have i1 : Integrable fun p : ℝ × ℝ => (freq c p.1 * freq d p.2) * (wave (symbol (w i) (w j) (p.1 / √(w i * (k+1)) + α) (p.2 / √(w j * (k+1)) + β)) k : ℂ) := by
    have := wc k
    refine fi.mul_bdd (c := (k:ℝ)+1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p => ?_)
    rw [norm_real]; exact wave_bound (symbol_small a0 b0 ab _ _) k
  have i2 : Integrable fun p : ℝ × ℝ => (freq c p.1 * freq d p.2) * ((Real.sin ((k+1) * Θ - (σ * (p.1^2/2) + τ * (p.2^2/2)) / Real.sin Θ) / Real.sin Θ : ℝ) : ℂ) := by
    refine fi.mul_bdd (c := 1 / Real.sin Θ) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p => ?_)
    rw [norm_real]; exact sm _
  simp_rw [ofReal_sub, mul_sub]
  rw [integral_sub i1 i2, ← G, K, ← mul_sub, inv_mul_cancel_left₀ sz]

/-- **The response at the corner `(0, 0)`** tends to `1/(2 ε)`. -/
theorem slow_sum (w : ι → ℝ) {i j : ι} (hij : i ≠ j) (a0 : 0 < w i) (b0 : 0 < w j) (ab : w i + w j < 1) {ε : ℝ} (ε0 : 0 < ε) :
    Tendsto (fun k : ℕ => gsum w i j k (√(w i * (k+1))) (√(w j * (k+1))) ε ε 0 0) atTop (𝓝 ((1/(2*ε) : ℝ) : ℂ)) := by
  have hc : 0 < (ε:ℂ).re := by simpa using ε0
  have β0 : 0 < 1/(4*ε) := by positivity
  have L := ((cone_limit a0 b0 ab β0).ofReal).const_mul (size ε * size ε)⁻¹
  have sz : size (ε:ℂ) * size ε = 4 * Real.pi * ε := by
    have e0 : (ε:ℂ) ≠ 0 := ofReal_ne_zero.mpr ε0.ne'
    rw [← sq, show size (ε:ℂ) = gau (1/(4*ε)) from rfl, gau_sq]; field_simp
  have e : (size (ε:ℂ) * size ε)⁻¹ * ((2 * Real.pi : ℝ) : ℂ) = ((1/(2*ε) : ℝ) : ℂ) := by
    have e0 : (ε:ℂ) ≠ 0 := ofReal_ne_zero.mpr ε0.ne'
    have p : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [sz]; push_cast; field_simp; norm_num
  rw [e] at L
  refine L.congr fun k => ?_
  have G := gsum_eq w hij k (√(w i * (k+1))) (√(w j * (k+1))) hc hc (Or.inl rfl) (Or.inl rfl)
  rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (size_ne hc) (size_ne hc)), G]
  refine integral_complex_ofReal.symm.trans ?_
  congr 1; funext p
  simp only [add_zero, freq]
  push_cast
  ring_nf
end FluxWitnessP10
