import SumRate

/-! Convergence of the scheme in exact arithmetic, with explicit rates.

The bounds hold for every time, every diffusivity and every stable sequence of timesteps. -/

set_option autoImplicit false

namespace FluxWitnessP5
open heat_1d.FiniteGrid heat_grid_bridge heat_reference FluxWitnessP3
open FluxWitnessP2 (dec Fin64)
open FluxWitnessP4

/-- The scheme in exact arithmetic against the exact solution, wave by wave. -/
theorem scheme_error {n : Nat} (hn : 0 < n) (D L : ℝ) (hD : 0 ≤ D) (hL : 0 < L) (a : Nat → ℝ)
    (ha : Summable fun m => |a m|) (t : Nat → ℝ) (t0 : ∀ j, 0 ≤ t j)
    (cfl : ∀ j, 2 * D * t j ≤ (L/n) * (L/n)) (K : Nat) (i : Fin n) :
    |evolve D (L/n) t (fun j : Fin n => cosineSeries a D L (cell (L/n) j) 0) K i -
      cosineSeries a D L (cell (L/n) i) (elapsed t K)| ≤
        ∑' m, |a m| * min 1 ((waveK L m)^2 * ((L/n)^2/2)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have el := heat_final2.elapsed_nonneg t t0 K
  have hstart (j : Fin n) : HasSum (fun m => a m * wave n m j)
      (cosineSeries a D L (cell (L/n) j) 0) := by
    have h1 := (term_summable a ha D L (cell (L/n) j) 0 (by simp)).hasSum
    have e : (fun m => a m * profile D (waveK L m) (cell (L/n) j) 0) =
        fun m => a m * wave n m j := by
      funext m
      rw [initial_value, cos_cell L hL]
    rw [e] at h1
    unfold cosineSeries
    rw [e]
    exact h1
  have evolved := evolve_hasSum D (L/n) t (fun m (j : Fin n) => a m * wave n m j) _ hstart K i
  have eD : effectiveDiffusivity D (L/n) ((L/n) * (L/n)) = D := by
    unfold effectiveDiffusivity
    field_simp
  have ewave (m : Nat) : evolve D (L/n) t (fun j : Fin n => a m * wave n m j) K i =
      a m * (totalGain D ((L/n) * (L/n)) t n m K * wave n m i) := by
    have h1 := evolve_linear D (L/n) (a m) t (wave n m) (fun _ : Fin n => 0) K
    simp only [add_zero] at h1
    have h2 := congrFun h1 i
    rw [evolve_zero] at h2
    have h3 := evolve_wave (n := n) D ((L/n) * (L/n)) (L/n) t hh.ne' (by positivity) m K
    rw [eD] at h3
    rw [h2, add_zero, h3]
  simp only [ewave] at evolved
  have exactSum : HasSum (fun m => a m * (heatFactor D L (elapsed t K) m * wave n m i))
      (cosineSeries a D L (cell (L/n) i) (elapsed t K)) := by
    have h1 := (term_summable a ha D L (cell (L/n) i) (elapsed t K) (mul_nonneg hD el)).hasSum
    have e : (fun m => a m * profile D (waveK L m) (cell (L/n) i) (elapsed t K)) =
        fun m => a m * (heatFactor D L (elapsed t K) m * wave n m i) := by
      funext m
      rw [← cos_cell L hL]
      rfl
    rw [e] at h1
    unfold cosineSeries
    rw [e]
    exact h1
  have near (m : Nat) : |totalGain D ((L/n) * (L/n)) t n m K - heatFactor D L (elapsed t K) m| ≤
      min 1 ((waveK L m)^2 * ((L/n)^2/2)) := by
    have hk : 0 ≤ waveK L m := by
      unfold waveK
      positivity
    have h1 := gain_rate D (L/n) (waveK L m) t K hD hh hk t0 cfl
    have angle : waveK L m * (L/n) / 2 = m * Real.pi / (2 * n) := by
      unfold waveK
      field_simp
    have e1 : totalGain D ((L/n) * (L/n)) t n m K =
        ∏ j ∈ Finset.range K, gain (D * t j / (L/n)^2) (waveK L m * (L/n) / 2) := by
      unfold totalGain
      rw [angle, sq]
    have e2 : heatFactor D L (elapsed t K) m = Real.exp (-(D * (waveK L m)^2 * elapsed t K)) := by
      unfold heatFactor
      congr 1
      ring
    have e3 : (waveK L m * (L/n))^2/2 = (waveK L m)^2 * ((L/n)^2/2) := by ring
    rw [e1, e2, ← e3]
    exact h1
  have hd := evolved.sub exactSum
  rw [← hd.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (weighted_summable a ha L _ (by positivity)).hasSum fun m => ?_
  rw [Real.norm_eq_abs, show a m * (totalGain D ((L/n) * (L/n)) t n m K * wave n m i) -
    a m * (heatFactor D L (elapsed t K) m * wave n m i) =
    a m * ((totalGain D ((L/n) * (L/n)) t n m K - heatFactor D L (elapsed t K) m) * wave n m i) by
      ring, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (near m)) (abs_nonneg _)

/-- **Second order.** If `∑ |a_m| k_m²` is finite, the error is at most `h²/2` times that sum. -/
theorem scheme_second_order {n : Nat} (hn : 0 < n) (D L : ℝ) (hD : 0 ≤ D) (hL : 0 < L)
    (a : Nat → ℝ) (ha : Summable fun m => |a m|)
    (hb : Summable fun m => |a m| * (waveK L m)^2) (t : Nat → ℝ) (t0 : ∀ j, 0 ≤ t j)
    (cfl : ∀ j, 2 * D * t j ≤ (L/n) * (L/n)) (K : Nat) (i : Fin n) :
    |evolve D (L/n) t (fun j : Fin n => cosineSeries a D L (cell (L/n) j) 0) K i -
      cosineSeries a D L (cell (L/n) i) (elapsed t K)| ≤
        (L/n)^2/2 * ∑' m, |a m| * (waveK L m)^2 :=
  (scheme_error hn D L hD hL a ha t t0 cfl K i).trans
    (sum_second_order a ha L _ (by positivity) hb)

theorem cell_mem {n : Nat} (L : ℝ) (hL : 0 < L) (i : Fin n) : cell (L/n) i ∈ Set.Icc 0 L := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · unfold cell
    positivity
  · have h2 : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    unfold cell
    rw [mul_div_assoc', div_le_iff₀ hn']
    nlinarith

/-- A `C²` profile and its cosine series agree at the cell centres. -/
theorem start_eq (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (D L : ℝ) (hL : 0 < L) {n : Nat} (i : Fin n) :
    cosineSeries (cosCoeff f L) D L (cell (L/n) i) 0 = f (cell (L/n) i) := by
  obtain ⟨h0, h1⟩ := cell_mem L hL i
  rw [cosineSeries_initial, (cosCoeff_hasSum f hf L hL _ h0 h1).tsum_eq]

theorem sum_smooth (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L B η : ℝ) (hL : 0 < L) (hη : 0 ≤ η)
    (hB : ∀ x ∈ Set.Icc 0 L, |deriv (deriv f) x| ≤ B) :
    ∑' m, |cosCoeff f L m| * min 1 ((waveK L m)^2 * η) ≤ 2 * roughness f L B * Real.sqrt η := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hL.le⟩)
  have R0 : 0 ≤ roughness f L B := by unfold roughness; positivity
  refine (sum_first_order (cosCoeff f L) L η (2 / L * roughness f L B) hL hη (by positivity)
    (cosCoeff_bound f hf L B hL hB)).trans (le_of_eq ?_)
  field_simp

/-- **Every `C²` profile.** The scheme is within `√2 R h` of the exact solution, for every time,
every diffusivity and every stable sequence of timesteps. `R` is `roughness f L B`. -/
theorem scheme_smooth {n : Nat} (hn : 0 < n) (D L B : ℝ) (hD : 0 ≤ D) (hL : 0 < L) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hB : ∀ x ∈ Set.Icc 0 L, |deriv (deriv f) x| ≤ B) (t : Nat → ℝ)
    (t0 : ∀ j, 0 ≤ t j) (cfl : ∀ j, 2 * D * t j ≤ (L/n) * (L/n)) (K : Nat) (i : Fin n) :
    |evolve D (L/n) t (fun j : Fin n => f (cell (L/n) j)) K i -
      cosineSeries (cosCoeff f L) D L (cell (L/n) i) (elapsed t K)| ≤
        Real.sqrt 2 * roughness f L B * (L/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have h1 := (scheme_error hn D L hD hL (cosCoeff f L) (cosCoeff_summable f hf L hL) t t0 cfl K
    i).trans (sum_smooth f hf L B ((L/n)^2/2) hL (by positivity) hB)
  have e : (fun j : Fin n => cosineSeries (cosCoeff f L) D L (cell (L/n) j) 0) =
      fun j => f (cell (L/n) j) := funext fun j => start_eq f hf D L hL j
  rw [e] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [h2]
  ring

/-- **Convergence.** For every `C²` profile and every tolerance there is a grid size from which on the
scheme stays within the tolerance: at every cell, for every number of steps, every diffusivity and
every stable sequence of timesteps. -/
theorem scheme_converges (L : ℝ) (hL : 0 < L) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ t : Nat → ℝ, (∀ j, 0 ≤ t j) →
      (∀ j, 2 * D * t j ≤ (L/n) * (L/n)) → ∀ (K : Nat) (i : Fin n),
        |evolve D (L/n) t (fun j : Fin n => f (cell (L/n) j)) K i -
          cosineSeries (cosCoeff f L) D L (cell (L/n) i) (elapsed t K)| ≤ ε := by
  have d1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1) (f := f)).mp (by rw [one_add_one_eq_two]; exact hf)
    exact h.2.2
  have c2 : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp d1).2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    c2.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt 2 * roughness f L B * L / ε)
  refine ⟨N, fun n hn D hD t t0 cfl K i => ?_⟩
  have n0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have n0' : (0:ℝ) < n := by exact_mod_cast n0
  refine (scheme_smooth n0 D L B hD hL f hf hB t t0 cfl K i).trans ?_
  rw [mul_div_assoc', div_le_iff₀ n0', mul_comm ε]
  rw [div_lt_iff₀ hε] at hN
  have : (N:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end FluxWitnessP5
