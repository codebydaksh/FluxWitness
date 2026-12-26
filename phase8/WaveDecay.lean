import HeatUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! How fast the scheme damps each wave.

Low waves, `k h ≤ π/2`: the scheme is close to the heat equation, and the gap itself decays.
High waves: the scheme damps every wave that does not look constant on the grid, like
`exp(-(S/h²) sin²(k h))` with `S = D t`. -/

set_option autoImplicit false

namespace FluxWitnessP8
open heat_1d.FiniteGrid heat_reference FluxWitnessP3 FluxWitnessP4 FluxWitnessP5

/-- One stable step damps a wave at least by `exp(-r sin² 2θ)`. -/
theorem gain_decay (r θ : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1/2) :
    gain r θ ≤ Real.exp (-(r * Real.sin (2 * θ)^2)) := by
  refine le_trans ?_ (Real.one_sub_le_exp_neg _)
  have hs := Real.sin_sq_add_cos_sq θ
  obtain ⟨s, es⟩ : ∃ s, s = Real.sin θ^2 := ⟨_, rfl⟩
  have ec : Real.cos θ^2 = 1 - s := by rw [es]; linarith
  have e2 : Real.sin (2 * θ)^2 = 4 * s * (1 - s) := by
    rw [Real.sin_two_mul, mul_pow, mul_pow, ec, ← es]
    ring
  have s0 : 0 ≤ s := by rw [es]; positivity
  rw [e2]
  unfold gain damp
  rw [← es]
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (mul_nonneg s0 s0)]

/-- `K` stable steps damp a wave at least by `exp(-(S/h²) sin²(k h))`, with `S = D t`. -/
theorem total_decay (D h θ : ℝ) (τ : Nat → ℝ) (K : Nat) (r0 : ∀ j, 0 ≤ D * τ j / h^2)
    (half : ∀ j, D * τ j / h^2 ≤ 1/2) :
    ∏ j ∈ Finset.range K, gain (D * τ j / h^2) θ ≤
      Real.exp (-(D * elapsed τ K / h^2 * Real.sin (2 * θ)^2)) := by
  induction K with
  | zero => simp [elapsed]
  | succ K ih =>
    have g0 := (gain_range _ θ (r0 K) (half K)).1
    rw [Finset.prod_range_succ]
    refine (mul_le_mul ih (gain_decay _ θ (r0 K) (half K)) g0 (Real.exp_pos _).le).trans
      (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    simp only [elapsed]
    ring

/-- `2/5 · x² ≤ sin² x` up to a right angle. -/
theorem sin_sq_lower (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ Real.pi/2) : 2/5 * x^2 ≤ Real.sin x^2 := by
  have h := Real.mul_le_sin h0 h1
  have hp := Real.pi_pos
  have p : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h2 : (2/Real.pi * x)^2 ≤ Real.sin x^2 := pow_le_pow_left₀ (by positivity) h 2
  have h3 : 2/5 * x^2 ≤ (2/Real.pi * x)^2 := by
    rw [mul_pow, div_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

/-- `x² exp(-x) ≤ 5/9`. The exact maximum is `4/e²`. -/
theorem sq_mul_exp_neg_le (x : ℝ) (hx : 0 ≤ x) : x^2 * Real.exp (-x) ≤ 5/9 := by
  have h1 := Real.add_one_le_exp (x/2 - 1)
  have e1 : Real.exp (x/2) = Real.exp 1 * Real.exp (x/2 - 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : 2.7 * (x/2) ≤ Real.exp (x/2) := by
    rw [e1]
    exact mul_le_mul he (by linarith) (by positivity) (Real.exp_pos _).le
  have h3 : (2.7 * (x/2))^2 ≤ Real.exp x := by
    have h := pow_le_pow_left₀ (by positivity) h2 2
    have e2 : Real.exp (x/2)^2 = Real.exp x := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rwa [e2] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  nlinarith [sq_nonneg x]

/-- **Low waves.** The gap to the heat equation after total time `t` is at most
`3/8 (k h)² y exp(-2/5 y)` with `y = D k² t`. -/
theorem low_gap (D h k : ℝ) (τ : Nat → ℝ) (K : Nat) (hD : 0 ≤ D) (hh : 0 < h) (hk : 0 ≤ k)
    (h0 : ∀ j, 0 ≤ τ j) (cfl : ∀ j, 2 * D * τ j ≤ h * h) (low : k * h ≤ Real.pi/2) :
    ∏ j ∈ Finset.range K, gain (D * τ j / h^2) (k * h / 2) -
        Real.exp (-(D * k^2 * elapsed τ K)) ≤
      3/8 * (k * h)^2 * (D * k^2 * elapsed τ K) * Real.exp (-(2/5 * (D * k^2 * elapsed τ K))) := by
  have half (j : Nat) : D * τ j / h^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [cfl j]
  have r0 (j : Nat) : 0 ≤ D * τ j / h^2 := div_nonneg (mul_nonneg hD (h0 j)) (by positivity)
  obtain ⟨q, hq⟩ : ∃ q, q = (k * h)^2 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q ≤ 5/2 := by
    have h := pow_le_pow_left₀ (by positivity) low 2
    rw [← hq] at h
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  induction K with
  | zero => simp [elapsed]
  | succ K ih =>
    obtain ⟨Y, hY⟩ : ∃ Y, Y = D * k^2 * elapsed τ K := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = D * k^2 * τ K := ⟨_, rfl⟩
    have eY : D * k^2 * elapsed τ (K+1) = Y + y := by
      rw [hY, hy]
      simp only [elapsed]
      ring
    have Y0 : 0 ≤ Y := by
      rw [hY]
      exact mul_nonneg (by positivity) (heat_final2.elapsed_nonneg τ h0 K)
    have y0 : 0 ≤ y := by rw [hy]; exact mul_nonneg (by positivity) (h0 K)
    have y1 : y ≤ q/2 := by
      rw [hy, hq]
      nlinarith [mul_le_mul_of_nonneg_left (cfl K) (sq_nonneg k)]
    obtain ⟨-, c2⟩ := gain_close D h k (τ K) hD hh hk (h0 K)
    have g0 := (gain_range _ (k * h / 2) (r0 K) (half K)).1
    -- one step decays at rate 2/5
    have g1 : gain (D * τ K / h^2) (k * h / 2) ≤ Real.exp (-(2/5 * y)) := by
      refine (gain_decay _ _ (r0 K) (half K)).trans (Real.exp_le_exp.mpr ?_)
      have s := sin_sq_lower (k * h) (by positivity) low
      have s2 := mul_le_mul_of_nonneg_left s (r0 K)
      have e : D * τ K / h^2 * (2/5 * (k * h)^2) = 2/5 * y := by
        rw [hy]
        field_simp
      rw [e] at s2
      rw [show 2 * (k * h / 2) = k * h by ring]
      linarith
    -- the new error of one step
    have g2 : gain (D * τ K / h^2) (k * h / 2) - Real.exp (-y) ≤ 3/16 * q * y := by
      have e1 : τ K * (D * h^2 * k^4/12 + D^3 * k^6 * τ K^2/6) = q * y/12 + y^3/6 := by
        rw [hq, hy]
        ring
      rw [e1, ← hy] at c2
      have h3 : y^3 ≤ (q/2 * (5/4)) * y := by
        have : y^2 ≤ q/2 * (5/4) := by nlinarith
        nlinarith
      nlinarith [mul_nonneg q0 y0]
    rw [Finset.prod_range_succ, eY]
    rw [← hY, ← hq] at ih
    rw [← hq]
    obtain ⟨P, hP⟩ : ∃ P, P = ∏ j ∈ Finset.range K, gain (D * τ j / h^2) (k * h / 2) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = gain (D * τ K / h^2) (k * h / 2) := ⟨_, rfl⟩
    rw [← hP] at ih ⊢
    rw [← hg] at g0 g1 g2 ⊢
    have split : P * g - Real.exp (-(Y+y)) =
        g * (P - Real.exp (-Y)) + (g - Real.exp (-y)) * Real.exp (-Y) := by
      rw [show -(Y+y) = -Y + -y by ring, Real.exp_add]
      ring
    have t1 : g * (P - Real.exp (-Y)) ≤ 3/8 * q * Y * Real.exp (-(2/5 * (Y+y))) := by
      have a1 := mul_le_mul_of_nonneg_left ih g0
      have a2 := mul_le_mul_of_nonneg_right g1
        (show 0 ≤ 3/8 * q * Y * Real.exp (-(2/5 * Y)) by positivity)
      refine (a1.trans a2).trans (le_of_eq ?_)
      rw [show -(2/5 * (Y+y)) = -(2/5 * y) + -(2/5 * Y) by ring, Real.exp_add]
      ring
    have t2 : (g - Real.exp (-y)) * Real.exp (-Y) ≤
        3/8 * q * y * Real.exp (-(2/5 * (Y+y))) := by
      have a1 := mul_le_mul_of_nonneg_right g2 (Real.exp_pos (-Y)).le
      have a2 : Real.exp (-Y) ≤ 2 * Real.exp (-(2/5 * (Y+y))) := by
        have b1 : Real.exp (-Y) ≤ Real.exp (1/2) * Real.exp (-(2/5 * (Y+y))) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have b2 : Real.exp (1/2) ≤ 2 := by
          have c1 : Real.exp (1/2)^2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]
            norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1/2)]
        exact b1.trans (mul_le_mul_of_nonneg_right b2 (Real.exp_pos _).le)
      have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 3/16 * q * y by positivity)
      linarith
    rw [split]
    linarith

/-- **Low waves, final form.** The gap is at most `4/3 h² / (D t)`, whatever the wave is. -/
theorem low_gap_time (D h k : ℝ) (τ : Nat → ℝ) (K : Nat) (hD : 0 ≤ D) (hh : 0 < h) (hk : 0 ≤ k)
    (h0 : ∀ j, 0 ≤ τ j) (cfl : ∀ j, 2 * D * τ j ≤ h * h) (low : k * h ≤ Real.pi/2)
    (hS : 0 < D * elapsed τ K) :
    ∏ j ∈ Finset.range K, gain (D * τ j / h^2) (k * h / 2) -
        Real.exp (-(D * k^2 * elapsed τ K)) ≤ 4/3 * h^2 / (D * elapsed τ K) := by
  refine (low_gap D h k τ K hD hh hk h0 cfl low).trans ?_
  obtain ⟨S, eS⟩ : ∃ S, S = D * elapsed τ K := ⟨_, rfl⟩
  rw [show D * k^2 * elapsed τ K = k^2 * S by rw [eS]; ring, ← eS]
  rw [← eS] at hS
  rw [le_div_iff₀ hS]
  have h1 := sq_mul_exp_neg_le (2/5 * (k^2 * S)) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 75/32 * h^2 by positivity)
  have e : 3/8 * (k * h)^2 * (k^2 * S) * Real.exp (-(2/5 * (k^2 * S))) * S =
      75/32 * h^2 * ((2/5 * (k^2 * S))^2 * Real.exp (-(2/5 * (k^2 * S)))) := by ring
  rw [e]
  nlinarith [sq_nonneg h]

end FluxWitnessP8
