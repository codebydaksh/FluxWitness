import Transform

/-! Adding up over time, with a factor `r ^ n`, `r < 1`. The sums have closed forms with one pole. -/
namespace FluxWitnessP9c
open Finset

/-- Real and imaginary part of `1 / (u - i e)`. -/
noncomputable def poleRe (u e : ℝ) : ℝ := u / (u^2 + e^2)
noncomputable def poleIm (u e : ℝ) : ℝ := e / (u^2 + e^2)

/-- The place and the width of the pole. -/
noncomputable def place (r ω h : ℝ) : ℝ := (r + 1/r) * Real.cos ω - 2 * h
noncomputable def width (r ω : ℝ) : ℝ := (1/r - r) * Real.sin ω

noncomputable def cosSum (N : ℕ) (r ω h : ℝ) : ℝ := ∑ k ∈ range N, r^(k+1) * Real.cos ((k+1) * ω) * wave h k
noncomputable def sinSum (N : ℕ) (r ω h : ℝ) : ℝ := ∑ k ∈ range N, r^(k+1) * Real.sin ((k+1) * ω) * wave h k

theorem geometric (t : ℂ) (h : ℝ) (N : ℕ) : (∑ k ∈ range (N+1), t^(k+1) * (wave h k : ℂ)) * (1 - 2 * h * t + t^2) =
    t - t^(N+2) * (wave h (N+1) : ℂ) + t^(N+3) * (wave h N : ℂ) := by
  induction N with
  | zero => simp [wave]; ring
  | succ N ih =>
    rw [sum_range_succ, add_mul, ih]
    simp only [wave]
    push_cast
    ring

theorem den_bound {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (ω : ℝ) {h : ℝ} (h1 : |h| ≤ 1) :
    (1-r)^2 ≤ ‖1 - 2 * (h:ℂ) * (r * Complex.exp (ω * Complex.I)) + (r * Complex.exp (ω * Complex.I))^2‖ := by
  obtain ⟨l, u⟩ := abs_le.mp h1
  set w := Real.arccos h
  have hw : (h:ℂ) = Complex.cos w := by rw [← Complex.ofReal_cos, Real.cos_arccos l u]
  set t : ℂ := r * Complex.exp (ω * Complex.I) with ht
  have nt : ‖t‖ = r := by rw [ht, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg r0]
  have f : 1 - 2 * (h:ℂ) * t + t^2 = (1 - t * Complex.exp (w * Complex.I)) * (1 - t * Complex.exp (-w * Complex.I)) := by
    have : Complex.exp (w * Complex.I) * Complex.exp (-w * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
    rw [hw, Complex.cos]
    linear_combination (- t^2) * this
  have b (z : ℂ) (hz : ‖z‖ = 1) : 1 - r ≤ ‖1 - t * z‖ := by
    have := norm_sub_norm_le (1:ℂ) (t * z)
    rwa [norm_one, norm_mul, nt, hz, mul_one] at this
  rw [f, norm_mul, sq]
  exact mul_le_mul (b _ (Complex.norm_exp_ofReal_mul_I w)) (b _ (by rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _))
    (by linarith) (norm_nonneg _)

/-- The partial sums are within 1 of the closed forms, for all large `N` at once. -/
theorem sums_close {r : ℝ} (r0 : 0 < r) (r1 : r < 1) : ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ h, |h| ≤ 1 → ∀ ω,
    |cosSum N r ω h - poleRe (place r ω h) (width r ω)| ≤ 1 ∧ |sinSum N r ω h - poleIm (place r ω h) (width r ω)| ≤ 1 := by
  have d0 : 0 < (1-r)^2 := by have : 0 < 1 - r := by linarith
                              positivity
  have lim : Filter.Tendsto (fun n : ℕ => 2 * ((n:ℝ) * r^n) + 3 * r^n) Filter.atTop (nhds 0) := by
    have a := (tendsto_self_mul_const_pow_of_lt_one r0.le r1).const_mul 2
    have b := (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul 3
    simpa using a.add b
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (lim.eventually (gt_mem_nhds d0))
  refine ⟨M+1, fun N hN h h1 ω => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N-1, by omega⟩
  specialize hM n (by omega)
  set t : ℂ := r * Complex.exp (ω * Complex.I) with ht
  have nt : ‖t‖ = r := by rw [ht, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg r0.le]
  have db := den_bound r0.le r1 ω h1
  rw [← ht] at db
  set den : ℂ := 1 - 2 * (h:ℂ) * t + t^2 with hden
  have den0 : den ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le d0 db)
  have t0 : t ≠ 0 := norm_pos_iff.mp (by rw [nt]; exact r0)
  have near : ‖∑ k ∈ range (n+1), t^(k+1) * (wave h k : ℂ) - t / den‖ ≤ 1 := by
    have e : ∑ k ∈ range (n+1), t^(k+1) * (wave h k : ℂ) - t / den =
        (- t^(n+2) * (wave h (n+1) : ℂ) + t^(n+3) * (wave h n : ℂ)) / den := by
      rw [eq_div_iff den0, sub_mul, div_mul_cancel₀ _ den0, geometric]; ring
    rw [e, norm_div, div_le_one (lt_of_lt_of_le d0 db)]
    refine le_trans ?_ db
    have b1 := wave_bound h1 (n+1)
    have b0 := wave_bound h1 n
    push_cast at b1
    have p1 : r^(n+2) ≤ r^n := pow_le_pow_of_le_one r0.le r1.le (by omega)
    have p2 : r^(n+3) ≤ r^n := pow_le_pow_of_le_one r0.le r1.le (by omega)
    calc _ ≤ ‖- t^(n+2) * (wave h (n+1) : ℂ)‖ + ‖t^(n+3) * (wave h n : ℂ)‖ := norm_add_le _ _
      _ = r^(n+2) * |wave h (n+1)| + r^(n+3) * |wave h n| := by
          simp only [norm_mul, norm_neg, norm_pow, nt, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ r^n * (n+1+1) + r^n * (n+1) := by gcongr
      _ ≤ (1-r)^2 := by linarith
  have q : t / den = ((poleRe (place r ω h) (width r ω) : ℝ) : ℂ) + ((poleIm (place r ω h) (width r ω) : ℝ) : ℂ) * Complex.I := by
    have hq : t * ((place r ω h : ℝ) - (width r ω : ℝ) * Complex.I) = den := by
      have r' : (r:ℂ) ≠ 0 := by exact_mod_cast r0.ne'
      have cs : Complex.cos ω ^ 2 = 1 - Complex.sin ω ^ 2 := by rw [← Complex.cos_sq_add_sin_sq ω]; ring
      rw [hden, ht, Complex.exp_mul_I, place, width]
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq, cs]
      ring
    have n0 : (place r ω h : ℂ) - (width r ω : ℝ) * Complex.I ≠ 0 := fun z => den0 (by rw [← hq, z, mul_zero])
    have s0 : (place r ω h)^2 + (width r ω)^2 ≠ 0 := by
      intro z
      have a : place r ω h = 0 := by nlinarith [sq_nonneg (place r ω h), sq_nonneg (width r ω)]
      have b : width r ω = 0 := by nlinarith [sq_nonneg (place r ω h), sq_nonneg (width r ω)]
      exact n0 (by rw [a, b]; simp)
    have s1 : ((place r ω h : ℂ))^2 + (width r ω : ℂ)^2 ≠ 0 := by exact_mod_cast s0
    rw [← hq, div_mul_cancel_left₀ t0, poleRe, poleIm]
    refine inv_eq_of_mul_eq_one_right ?_
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have parts : ∑ k ∈ range (n+1), t^(k+1) * (wave h k : ℂ) = ((cosSum (n+1) r ω h : ℝ) : ℂ) + ((sinSum (n+1) r ω h : ℝ) : ℂ) * Complex.I := by
    rw [cosSum, sinSum]
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [ht, mul_pow, ← Complex.exp_nat_mul, show ((k+1 : ℕ):ℂ) * (ω * Complex.I) = ((k+1) * ω) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    ring
  rw [parts, q] at near
  constructor
  · refine le_trans ?_ near
    have := Complex.abs_re_le_norm (((cosSum (n+1) r ω h : ℝ) : ℂ) + ((sinSum (n+1) r ω h : ℝ) : ℂ) * Complex.I -
      (((poleRe (place r ω h) (width r ω) : ℝ) : ℂ) + ((poleIm (place r ω h) (width r ω) : ℝ) : ℂ) * Complex.I))
    simpa using this
  · refine le_trans ?_ near
    have := Complex.abs_im_le_norm (((cosSum (n+1) r ω h : ℝ) : ℂ) + ((sinSum (n+1) r ω h : ℝ) : ℂ) * Complex.I -
      (((poleRe (place r ω h) (width r ω) : ℝ) : ℂ) + ((poleIm (place r ω h) (width r ω) : ℝ) : ℂ) * Complex.I))
    simpa using this

/-- Away from the pole both parts are bounded. -/
theorem pole_bound {u e m : ℝ} (m0 : 0 < m) (h : m ≤ |u|) : |poleRe u e| ≤ 1/m ∧ |poleIm u e| ≤ 1/m := by
  have u2 : m * |u| ≤ u^2 := by rw [← sq_abs u, sq]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have s : 0 < u^2 + e^2 := by nlinarith [sq_nonneg e, mul_pos m0 (lt_of_lt_of_le m0 h)]
  constructor
  · rw [poleRe, abs_div, abs_of_pos s, div_le_div_iff₀ s m0]; nlinarith [sq_nonneg e]
  · rw [poleIm, abs_div, abs_of_pos s, div_le_div_iff₀ s m0]
    have : m^2 ≤ u^2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ m0.le h 2
    nlinarith [sq_nonneg (|e| - m), sq_abs e]
end FluxWitnessP9c
