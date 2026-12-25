import WaveGain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Explicit bounds for the method error of one wave.

The exact solution multiplies the wave by `exp(-λ t)` with `λ = D k²`. The scheme multiplies it by
its total gain, which is never smaller. The difference is at most `D (h² k⁴ / 12 + D² k⁶ c² / 6)`
times the smaller of the elapsed time and `1/λ + c`, where `c` bounds the timesteps. -/

set_option autoImplicit false

namespace FluxWitnessP4
open heat_1d.FiniteGrid

theorem exp_neg_le_quadratic (z : ℝ) (hz : 0 ≤ z) : Real.exp (-z) ≤ 1 - z + z^2/2 := by
  have h := Real.quadratic_le_exp_of_nonneg hz
  have hp : 0 < Real.exp z := Real.exp_pos z
  have hq : 0 < 1 - z + z^2/2 := by nlinarith [sq_nonneg (z - 1)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hp]
  have h1 : (1 - z + z^2/2) * (1 + z + z^2/2) ≤ (1 - z + z^2/2) * Real.exp z :=
    mul_le_mul_of_nonneg_left h hq.le
  nlinarith [sq_nonneg (z^2)]

theorem quadratic_le_exp_neg (z : ℝ) (hz : 0 ≤ z) : 1 - z + z^2/2 ≤ Real.exp (-z) + z^3/6 := by
  let f : ℝ → ℝ := fun x => Real.exp (-x) + x^3/6 - (1 - x + x^2/2)
  have hd (x : ℝ) : HasDerivAt f (-Real.exp (-x) + x^2/2 - (-1 + x)) x := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      exact (hasDerivAt_neg' x).exp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => x^3/6) (x^2/2) x := by
      exact ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by push_cast; ring)
    have h3 : HasDerivAt (fun x : ℝ => 1 - x + x^2/2) (-1 + x) x := by
      exact (((hasDerivAt_id' x).const_sub 1).fun_add
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by push_cast; ring)
    exact (h1.fun_add h2).fun_sub h3
  have mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have := exp_neg_le_quadratic x (le_of_lt hx)
    linarith
  have h := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  simp only [f, neg_zero, Real.exp_zero] at h
  norm_num at h
  linarith

/-- `x² - sin² x ≤ x⁴ / 3`. -/
theorem sq_sub_sin_sq (x : ℝ) (hx : 0 ≤ x) : x^2 - Real.sin x ^ 2 ≤ x^4/3 := by
  -- sin y ≥ y - y³/6 for y ≥ 0
  let f : ℝ → ℝ := fun y => Real.sin y - (y - y^3/6)
  have hd (y : ℝ) : HasDerivAt f (Real.cos y - (1 - y^2/2)) y := by
    have h2 : HasDerivAt (fun y : ℝ => y - y^3/6) (1 - y^2/2) y := by
      exact ((hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 3 y).div_const 6)).congr_deriv
        (by push_cast; ring)
    exact (Real.hasDerivAt_sin y).fun_sub h2
  have mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(hd y).deriv]
    have := Real.one_sub_sq_div_two_le_cos (x := y)
    linarith
  have h := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f, Real.sin_zero] at h
  norm_num at h
  by_cases hsmall : x ≤ 1
  · have h0 : 0 ≤ x - x^3/6 := by nlinarith [mul_nonneg hx hx, pow_nonneg hx 3]
    have hsq : (x - x^3/6)^2 ≤ Real.sin x ^ 2 := by
      apply pow_le_pow_left₀ h0
      linarith
    nlinarith [sq_nonneg (x^3)]
  · by_cases hmid : x ≤ 2
    · have h0 : 0 ≤ x - x^3/6 := by nlinarith [mul_nonneg hx hx, not_le.mp hsmall]
      have hsq : (x - x^3/6)^2 ≤ Real.sin x ^ 2 := by
        apply pow_le_pow_left₀ h0
        linarith
      nlinarith [sq_nonneg (x^3)]
    · have hx2 := not_le.mp hmid
      have h4 : 4 ≤ x^2 := by nlinarith
      have h5 : x^2 * 4 ≤ x^2 * x^2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg x)
      have h6 : x^4 = x^2 * x^2 := by ring
      rw [h6]
      linarith [sq_nonneg (Real.sin x)]

/-- One step: the gain is at least the exact factor, and close to it. -/
theorem gain_close (D h k τ : ℝ) (hD : 0 ≤ D) (hh : 0 < h) (hk : 0 ≤ k) (hτ : 0 ≤ τ) :
    Real.exp (-(D * k^2 * τ)) ≤ gain (D * τ / h^2) (k * h / 2) ∧
      gain (D * τ / h^2) (k * h / 2) ≤
        Real.exp (-(D * k^2 * τ)) + τ * (D * h^2 * k^4/12 + D^3 * k^6 * τ^2/6) := by
  obtain ⟨z, hz⟩ : ∃ z, z = damp (D * τ / h^2) (k * h / 2) := ⟨_, rfl⟩
  have hθ : 0 ≤ k * h / 2 := by positivity
  have hsin : Real.sin (k * h / 2) ^ 2 ≤ (k * h / 2)^2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (k * h / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := k * h / 2)) 2
  have hr : 0 ≤ 4 * (D * τ / h^2) := by positivity
  have z0 : 0 ≤ z := by
    rw [hz]
    unfold damp
    positivity
  have ex : D * k^2 * τ = 4 * (D * τ / h^2) * (k * h / 2)^2 := by
    field_simp
    ring
  have zx : z ≤ D * k^2 * τ := by
    rw [ex, hz]
    exact mul_le_mul_of_nonneg_left hsin hr
  have xz : D * k^2 * τ - z ≤ τ * (D * h^2 * k^4/12) := by
    have h1 := mul_le_mul_of_nonneg_left (sq_sub_sin_sq (k * h / 2) hθ) hr
    have e : 4 * (D * τ / h^2) * ((k * h / 2)^4/3) = τ * (D * h^2 * k^4/12) := by
      field_simp
      ring
    rw [e] at h1
    rw [ex, hz]
    unfold damp
    linarith
  have g1 := exp_neg_le_quadratic z z0
  have g2 := quadratic_le_exp_neg z z0
  have eg : gain (D * τ / h^2) (k * h / 2) = 1 - z + z^2/2 := by rw [hz]; rfl
  rw [eg]
  constructor
  · exact (Real.exp_le_exp.mpr (by linarith)).trans g1
  · -- exp(-z) - exp(-x) ≤ x - z
    have h1 : Real.exp (-z) ≤ Real.exp (-(D * k^2 * τ)) + (D * k^2 * τ - z) := by
      have h2 := Real.add_one_le_exp (z - D * k^2 * τ)
      have h3 : Real.exp (-(D * k^2 * τ)) = Real.exp (-z) * Real.exp (z - D * k^2 * τ) := by
        rw [← Real.exp_add]
        ring_nf
      have h4 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h5 := Real.exp_nonneg (-z)
      nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr zx)]
    have h6 : z^3/6 ≤ τ * (D^3 * k^6 * τ^2/6) := by
      have h7 := pow_le_pow_left₀ z0 zx 3
      have e : τ * (D^3 * k^6 * τ^2/6) = (D * k^2 * τ)^3/6 := by ring
      rw [e]
      linarith
    linarith

/-- The time during which a wave with decay rate `lam` can pick up error. -/
noncomputable def activeTime (lam cap t : ℝ) : ℝ :=
  if lam = 0 then t else min t (1/lam + cap)

/-- The sum of `dt_j exp(-λ t_j)` is at most the active time. -/
theorem damped_sum (lam cap : ℝ) (τ : Nat → ℝ) (K : Nat) (hl : 0 ≤ lam) (hcap0 : 0 ≤ cap)
    (h0 : ∀ j, 0 ≤ τ j) (h1 : ∀ j, τ j ≤ cap) :
    ∑ j ∈ Finset.range K, τ j * Real.exp (-(lam * elapsed τ j)) ≤
      activeTime lam cap (elapsed τ K) := by
  have el := heat_final2.elapsed_nonneg τ h0
  have hA : ∑ j ∈ Finset.range K, τ j * Real.exp (-(lam * elapsed τ j)) ≤ elapsed τ K := by
    induction K with
    | zero => simp [elapsed]
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have : Real.exp (-(lam * elapsed τ K)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl (el K)))
      have := mul_le_mul_of_nonneg_left this (h0 K)
      simp only [elapsed]
      linarith
  unfold activeTime
  split_ifs with hz
  · exact hA
  · have hl' : 0 < lam := lt_of_le_of_ne hl (Ne.symm hz)
    refine le_min hA ?_
    have hc : 0 ≤ 1/lam + cap := by positivity
    have hB : ∑ j ∈ Finset.range K, τ j * Real.exp (-(lam * elapsed τ j)) ≤
        (1/lam + cap) * (1 - Real.exp (-(lam * elapsed τ K))) := by
      clear hA
      induction K with
      | zero => simp [elapsed]
      | succ K ih =>
        rw [Finset.sum_range_succ]
        obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(lam * elapsed τ K)) := ⟨_, rfl⟩
        have hE0 : 0 ≤ E := by rw [hE]; exact Real.exp_nonneg _
        have e1 : Real.exp (-(lam * elapsed τ (K+1))) = E * Real.exp (-(lam * τ K)) := by
          rw [hE, ← Real.exp_add]
          simp only [elapsed]
          ring_nf
        obtain ⟨x, hx⟩ : ∃ x, x = lam * τ K := ⟨_, rfl⟩
        have x0 : 0 ≤ x := by rw [hx]; exact mul_nonneg hl (h0 K)
        -- x ≤ (1 + x) (1 - exp(-x))
        have key : x ≤ (1 + x) * (1 - Real.exp (-x)) := by
          have h2 := Real.add_one_le_exp x
          have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
          have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-x))
          nlinarith
        have step : τ K ≤ (1/lam + cap) * (1 - Real.exp (-x)) := by
          have h5 : τ K = x / lam := by rw [hx]; field_simp
          have h6 : 0 ≤ 1 - Real.exp (-x) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          have h7 : (1 + x) / lam ≤ 1/lam + cap := by
            rw [add_div]
            have : x / lam ≤ cap := by rw [← h5]; exact h1 K
            linarith
          calc τ K = x / lam := h5
            _ ≤ (1 + x) * (1 - Real.exp (-x)) / lam := div_le_div_of_nonneg_right key hl
            _ = (1 + x) / lam * (1 - Real.exp (-x)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h7 h6
        have h8 := mul_le_mul_of_nonneg_right step hE0
        rw [← hE] at ih ⊢
        rw [e1, ← hx]
        nlinarith
    refine hB.trans (mul_le_of_le_one_right hc ?_)
    linarith [Real.exp_nonneg (-(lam * elapsed τ K))]

/-- **Method error of one wave.** The scheme never damps a wave faster than the heat equation,
and the difference is small even for high waves. -/
theorem totalGain_close (D h k cap : ℝ) (τ : Nat → ℝ) (K : Nat) (hD : 0 ≤ D) (hh : 0 < h)
    (hk : 0 ≤ k) (hcap0 : 0 ≤ cap) (h0 : ∀ j, 0 ≤ τ j) (h1 : ∀ j, τ j ≤ cap)
    (hst : ∀ j, D * τ j / h^2 ≤ 1/2) :
    let G := ∏ j ∈ Finset.range K, gain (D * τ j / h^2) (k * h / 2)
    Real.exp (-(D * k^2 * elapsed τ K)) ≤ G ∧
      G - Real.exp (-(D * k^2 * elapsed τ K)) ≤
        (D * h^2 * k^4/12 + D^3 * k^6 * cap^2/6) *
          activeTime (D * k^2) cap (elapsed τ K) := by
  intro G
  have hlam : 0 ≤ D * k^2 := by positivity
  have hc : 0 ≤ D * h^2 * k^4/12 + D^3 * k^6 * cap^2/6 := by positivity
  have main : Real.exp (-(D * k^2 * elapsed τ K)) ≤ G ∧
      G - Real.exp (-(D * k^2 * elapsed τ K)) ≤
        (D * h^2 * k^4/12 + D^3 * k^6 * cap^2/6) *
          ∑ j ∈ Finset.range K, τ j * Real.exp (-(D * k^2 * elapsed τ j)) := by
    induction K with
    | zero => simp [G, elapsed]
    | succ K ih =>
      obtain ⟨P, hP⟩ : ∃ P, P = ∏ j ∈ Finset.range K, gain (D * τ j / h^2) (k * h / 2) :=
        ⟨_, rfl⟩
      obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(D * k^2 * elapsed τ K)) := ⟨_, rfl⟩
      dsimp only at ih
      rw [← hP, ← hE] at ih
      obtain ⟨ih1, ih2⟩ := ih
      have eG : G = P * gain (D * τ K / h^2) (k * h / 2) := by
        rw [hP]
        exact Finset.prod_range_succ _ _
      have eE : Real.exp (-(D * k^2 * elapsed τ (K+1))) = E * Real.exp (-(D * k^2 * τ K)) := by
        rw [hE, ← Real.exp_add]
        simp only [elapsed]
        ring_nf
      obtain ⟨c1, c2⟩ := gain_close D h k (τ K) hD hh hk (h0 K)
      obtain ⟨g0, g1⟩ := gain_range (D * τ K / h^2) (k * h / 2)
        (div_nonneg (mul_nonneg hD (h0 K)) (sq_nonneg h)) (hst K)
      have E0 : 0 ≤ E := by rw [hE]; exact Real.exp_nonneg _
      have hstep : τ K * (D * h^2 * k^4/12 + D^3 * k^6 * (τ K)^2/6) ≤
          τ K * (D * h^2 * k^4/12 + D^3 * k^6 * cap^2/6) := by
        apply mul_le_mul_of_nonneg_left _ (h0 K)
        have h2 := pow_le_pow_left₀ (h0 K) (h1 K) 2
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ D^3 * k^6)
        linarith
      rw [Finset.sum_range_succ, eG, eE, ← hE]
      constructor
      · exact mul_le_mul ih1 c1 (Real.exp_nonneg _) (E0.trans ih1)
      · have h4 : (P - E) * gain (D * τ K / h^2) (k * h / 2) ≤ P - E :=
          mul_le_of_le_one_right (sub_nonneg.mpr ih1) g1
        have h5 : E * (gain (D * τ K / h^2) (k * h / 2) - Real.exp (-(D * k^2 * τ K))) ≤
            E * (τ K * (D * h^2 * k^4/12 + D^3 * k^6 * cap^2/6)) :=
          mul_le_mul_of_nonneg_left (by linarith) E0
        nlinarith
  exact ⟨main.1, main.2.trans (mul_le_mul_of_nonneg_left
    (damped_sum _ cap τ K hlam hcap0 h0 h1) hc)⟩

end FluxWitnessP4
