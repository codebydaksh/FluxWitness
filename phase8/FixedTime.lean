import FixedTimeSum

/-! Second order at a fixed time, for every `C²` profile.

Phase 5 has first order for all times at once. Here the time is fixed,
and the error is at most `(2R/L) (1 + L²/(D t)) h²`. -/

set_option autoImplicit false

namespace FluxWitnessP8
open heat_1d.FiniteGrid heat_grid_bridge heat_reference FluxWitnessP3
open FluxWitnessP2 (dec Fin64)
open FluxWitnessP4 FluxWitnessP5

theorem waveK_nonneg (L : ℝ) (hL : 0 < L) (m : Nat) : 0 ≤ waveK L m := by
  unfold waveK
  positivity

/-- Method error of all waves at time `t`, in exact arithmetic. -/
theorem gain_sum (n : Nat) (hn : 0 < n) (D L C : ℝ) (hD : 0 ≤ D) (hL : 0 < L) (hC : 0 ≤ C)
    (a : Nat → ℝ) (ha : ∀ m, |a m| * (waveK L m)^2 ≤ C) (t : Nat → ℝ) (t0 : ∀ j, 0 ≤ t j)
    (cfl : ∀ j, 2 * D * t j ≤ (L/n) * (L/n)) (K : Nat) (hS : 0 < D * elapsed t K) :
    Summable (fun m => |a m| *
      (∏ j ∈ Finset.range K, gain (D * t j / (L/n)^2) (waveK L m * (L/n) / 2) -
        Real.exp (-(D * (waveK L m)^2 * elapsed t K)))) ∧
    ∑' m, |a m| *
      (∏ j ∈ Finset.range K, gain (D * t j / (L/n)^2) (waveK L m * (L/n) / 2) -
        Real.exp (-(D * (waveK L m)^2 * elapsed t K))) ≤
      C * (1 + L^2/(D * elapsed t K)) * (L/n)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have half (j : Nat) : D * t j / (L/n)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [cfl j]
  have r0 (j : Nat) : 0 ≤ D * t j / (L/n)^2 := div_nonneg (mul_nonneg hD (t0 j)) (by positivity)
  have D0 : 0 < D := by
    rcases hD.eq_or_lt with h | h
    · rw [← h] at hS
      simp at hS
    · exact h
  have hcap (j : Nat) : t j ≤ (L/n)^2/(2*D) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [cfl j]
  have angle (m : Nat) : waveK L m * (L/n) = (m:ℝ) * Real.pi / n := by
    unfold waveK
    field_simp
  refine fixed_time_sum n hn L (D * elapsed t K) C hL hS hC a _ ha (fun m => ?_) ?_
    (fun m hm => ?_) (fun m => ?_)
  · exact sub_nonneg.mpr (totalGain_close D (L/n) (waveK L m) ((L/n)^2/(2*D)) t K hD hh
      (waveK_nonneg L hL m) (by positivity) t0 hcap half).1
  · have : waveK L 0 = 0 := by simp [waveK]
    simp [this, gain, damp]
  · refine low_gap_time D (L/n) (waveK L m) t K hD hh (waveK_nonneg L hL m) t0 cfl ?_ hS
    rw [angle, div_le_div_iff₀ hn' (by norm_num)]
    have : (2:ℝ) * m ≤ n := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  · have h := total_decay D (L/n) (waveK L m * (L/n) / 2) t K r0 half
    rw [show 2 * (waveK L m * (L/n) / 2) = waveK L m * (L/n) by ring, angle] at h
    rw [angle]
    linarith [Real.exp_pos (-(D * (waveK L m)^2 * elapsed t K))]

/-- The effect of a small change in `D t` on one wave, at a fixed time. -/
theorem heat_shift (k S W S0 : ℝ) (h0 : 0 < S0) (h1 : S0 ≤ S) (h2 : S0 ≤ W) :
    |Real.exp (-(k^2 * S)) - Real.exp (-(k^2 * W))| ≤ |S - W| / S0 := by
  have one (S W : ℝ) (h1 : S0 ≤ S) (h : S ≤ W) :
      |Real.exp (-(k^2 * S)) - Real.exp (-(k^2 * W))| ≤ |S - W| / S0 := by
    have k0 := sq_nonneg k
    have e : Real.exp (-(k^2 * W)) = Real.exp (-(k^2 * S)) * Real.exp (-(k^2 * (W - S))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have m1 : Real.exp (-(k^2 * W)) ≤ Real.exp (-(k^2 * S)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have m2 := Real.one_sub_le_exp_neg (k^2 * (W - S))
    have m3 : k^2 * S0 * Real.exp (-(k^2 * S)) ≤ 1 := by
      have a := mul_exp_neg_le (k^2 * S)
      have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 k0)
        (Real.exp_pos (-(k^2 * S))).le
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr m1), abs_of_nonpos (sub_nonpos.mpr h), le_div_iff₀ h0, e]
    have p := Real.exp_pos (-(k^2 * S))
    have m4 := mul_le_mul_of_nonneg_left m2 p.le
    have m5 := mul_le_mul_of_nonneg_right m3 (sub_nonneg.mpr h)
    have m6 := mul_le_mul_of_nonneg_right m4 h0.le
    nlinarith
  rcases le_total S W with h | h
  · exact one S W h1 h
  · rw [abs_sub_comm, abs_sub_comm S W]
    exact one W S h2 h

/-- The same for all waves together. -/
theorem shift_sum (L C S W S0 : ℝ) (hL : 0 < L) (h0 : 0 < S0) (h1 : S0 ≤ S)
    (h2 : S0 ≤ W) (a : Nat → ℝ) (ha : ∀ m, |a m| * (waveK L m)^2 ≤ C) :
    Summable (fun m => |a m| *
      |Real.exp (-((waveK L m)^2 * S)) - Real.exp (-((waveK L m)^2 * W))|) ∧
    ∑' m, |a m| * |Real.exp (-((waveK L m)^2 * S)) - Real.exp (-((waveK L m)^2 * W))| ≤
      C * (L^2/(6 * S0)) * |S - W| := by
  have pp := Real.pi_pos
  have C0 : 0 ≤ C := (mul_nonneg (abs_nonneg _) (sq_nonneg _)).trans (ha 0)
  have bound (m : Nat) : |a m| *
      |Real.exp (-((waveK L m)^2 * S)) - Real.exp (-((waveK L m)^2 * W))| ≤
        C * L^2/Real.pi^2 * (|S - W| / S0) * (1/(m:ℝ)^2) := by
    rcases Nat.eq_zero_or_pos m with e | hm
    · subst e
      simp [waveK]
    have m' : (0:ℝ) < m := by exact_mod_cast hm
    have size : |a m| ≤ C * L^2/Real.pi^2 * (1/(m:ℝ)^2) := by
      have h := ha m
      unfold waveK at h
      rw [show C * L^2/Real.pi^2 * (1/(m:ℝ)^2) = C / ((m:ℝ) * Real.pi / L)^2 by field_simp,
        le_div_iff₀ (by positivity)]
      exact h
    refine (mul_le_mul size (heat_shift (waveK L m) S W S0 h0 h1 h2) (abs_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  have s := zeta_sum.mul_left (C * L^2/Real.pi^2 * (|S - W| / S0))
  have sm := Summable.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (abs_nonneg _)) bound
    s.summable
  refine ⟨sm, (hasSum_le bound sm.hasSum s).trans (le_of_eq ?_)⟩
  field_simp

/-- The exact scheme against the exact solution, as an exact sum over waves. -/
theorem scheme_sum {n : Nat} (hn : 0 < n) (D L : ℝ) (hD : 0 ≤ D) (hL : 0 < L) (a : Nat → ℝ)
    (ha : Summable fun m => |a m|) (t : Nat → ℝ) (t0 : ∀ j, 0 ≤ t j) (K : Nat) (F : Nat → ℝ)
    (hF : ∀ m, |∏ j ∈ Finset.range K, gain (D * t j / (L/n)^2) (waveK L m * (L/n) / 2) -
      Real.exp (-(D * (waveK L m)^2 * elapsed t K))| ≤ F m)
    (sF : Summable fun m => |a m| * F m) (i : Fin n) :
    |evolve D (L/n) t (fun j : Fin n => cosineSeries a D L (cell (L/n) j) 0) K i -
      cosineSeries a D L (cell (L/n) i) (elapsed t K)| ≤ ∑' m, |a m| * F m := by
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
  have near (m : Nat) :
      |totalGain D ((L/n) * (L/n)) t n m K - heatFactor D L (elapsed t K) m| ≤ F m := by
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
    rw [e1, e2]
    exact hF m
  have hd := evolved.sub exactSum
  rw [← hd.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded sF.hasSum fun m => ?_
  rw [Real.norm_eq_abs, show a m * (totalGain D ((L/n) * (L/n)) t n m K * wave n m i) -
    a m * (heatFactor D L (elapsed t K) m * wave n m i) =
    a m * ((totalGain D ((L/n) * (L/n)) t n m K - heatFactor D L (elapsed t K) m) * wave n m i) by
      ring, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (near m)) (abs_nonneg _)

/-- **Second order at a fixed time, exact arithmetic.** For every `C²` profile and every classical
solution `u` of the heat problem, the scheme after total time `t = elapsed τ K > 0` is within
`(2R/L) (1 + L²/(D t)) h²` of `u`. `R` is `roughness f L B`. -/
theorem scheme_fixed_time {n : Nat} (hn : 0 < n) (D L T B : ℝ) (hD : 0 < D) (hL : 0 < L)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hB : ∀ x ∈ Set.Icc 0 L, |deriv (deriv f) x| ≤ B)
    (u : ℝ → ℝ → ℝ) (hu : HeatSolution D L T f u) (τ : Nat → ℝ) (t0 : ∀ j, 0 ≤ τ j)
    (cfl : ∀ j, 2 * D * τ j ≤ (L/n) * (L/n)) (K : Nat) (ht : 0 < elapsed τ K)
    (htT : elapsed τ K ≤ T) (i : Fin n) :
    |evolve D (L/n) τ (fun j : Fin n => f (cell (L/n) j)) K i - u (cell (L/n) i) (elapsed τ K)| ≤
      2 / L * roughness f L B * (1 + L^2/(D * elapsed τ K)) * (L/n)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hL.le⟩)
  have R0 : 0 ≤ 2 / L * roughness f L B := by unfold roughness; positivity
  have half (j : Nat) : D * τ j / (L/n)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [cfl j]
  have hcap (j : Nat) : τ j ≤ (L/n)^2/(2*D) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [cfl j]
  obtain ⟨s1, s2⟩ := gain_sum n hn D L _ hD.le hL R0 (cosCoeff f L)
    (cosCoeff_bound f hf L B hL hB) τ t0 cfl K (mul_pos hD ht)
  have h := scheme_sum hn D L hD.le hL (cosCoeff f L) (cosCoeff_summable f hf L hL) τ t0 K _
    (fun m => (abs_of_nonneg (sub_nonneg.mpr (totalGain_close D (L/n) (waveK L m)
      ((L/n)^2/(2*D)) τ K hD.le hh (waveK_nonneg L hL m) (by positivity) t0 hcap half).1)).le)
    s1 i
  have e : (fun j : Fin n => cosineSeries (cosCoeff f L) D L (cell (L/n) j) 0) =
      fun j => f (cell (L/n) j) := funext fun j => start_eq f hf D L hL j
  rw [e] at h
  rw [heat_is_series D L T hD hL f hf u hu _ _ (cell_mem L hL i) ⟨ht.le, htT⟩]
  exact h.trans s2

/-- **The program at a fixed time, for every `C²` profile and every classical solution.**

`S0` is a lower bound for the stored and the intended value of diffusivity times time. The error is at
most: starting values, plus a second-order term, plus the gap between stored and intended
parameters, plus rounding. -/
theorem program_fixed_time {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat)
    (hK : (K:ℝ) ≤ 10^13) (p : Params d q) (st : ∀ j, j < K → Step d q (τ j)) (v : Array Float)
    (hs : v.size = n) (hfin : AllFinite n v) (hn : 0 < n) (D L T : ℝ) (hD : 0 < D) (hL : 0 < L)
    (hT : 0 < T) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (B eps0 A S0 : ℝ)
    (hB : ∀ x ∈ Set.Icc 0 L, |deriv (deriv f) x| ≤ B) (u : ℝ → ℝ → ℝ)
    (hu : HeatSolution D L T f u) (h0 : 0 < S0) (h1 : S0 ≤ effD d q (L/n) * storedTime τ K)
    (h2 : S0 ≤ D * T) (hinit : ∀ i : Fin n, |val v i - f (cell (L/n) i)| ≤ eps0)
    (hA : ∀ i : Fin n, |val v i| ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (run d q τ K v).size = n ∧ AllFinite n (run d q τ K v) ∧ ∀ i : Fin n,
      |val (run d q τ K v) i - u (cell (L/n) i) T| ≤
        eps0 + 2 / L * roughness f L B *
          ((1 + L^2/S0) * (L/n)^2 + L^2/(6 * S0) * gap d q τ K (L/n) D T) +
          13 * K * A / 2^53 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hL.le⟩)
  have R0 : 0 ≤ 2 / L * roughness f L B := by unfold roughness; positivity
  have hq : 0 < dec q := lt_of_lt_of_le (by positivity) p.q0
  have hE : 0 ≤ effD d q (L/n) := effectiveDiffusivity_nonnegative _ _ _ p.d0 hq.le
  obtain ⟨t, t0, -, tcfl, agree⟩ := padded (d := d) τ K (L/n) (2^200) hq st (by positivity)
    (fun j hj => (st j hj).t1)
  have eT : storedTime τ K = elapsed t K := elapsed_congr _ _ K agree
  have hS : 0 < effD d q (L/n) * elapsed t K := by rw [← eT]; exact h0.trans_le h1
  have conv (x : ℝ) : effD d q (L/n) * x / (L/n)^2 = dec d * x / dec q := by
    unfold effD effectiveDiffusivity
    field_simp
  have same (m : Nat) : schemeFactor d q τ n K m =
      ∏ j ∈ Finset.range K, gain (effD d q (L/n) * t j / (L/n)^2) (waveK L m * (L/n) / 2) := by
    have angle : waveK L m * (L/n) / 2 = m * Real.pi / (2 * n) := by
      unfold waveK
      field_simp
    unfold schemeFactor totalGain
    refine Finset.prod_congr rfl fun j hj => ?_
    dsimp only
    rw [conv, angle, agree j (Finset.mem_range.mp hj)]
  obtain ⟨E, hEd⟩ : ∃ E, E = effD d q (L/n) := ⟨_, rfl⟩
  rw [← hEd] at hE hS h1 same tcfl
  have E0 : 0 < E := by
    rcases hE.eq_or_lt with h | h
    · rw [← h] at hS
      simp at hS
    · exact h
  have half (j : Nat) : E * t j / (L/n)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [tcfl j]
  have hcap (j : Nat) : t j ≤ (L/n)^2/(2*E) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [tcfl j]
  have size := cosCoeff_bound f hf L B hL hB
  obtain ⟨s1, s2⟩ := gain_sum n hn E L _ hE hL R0 (cosCoeff f L) size t t0 tcfl K hS
  obtain ⟨g1, g2⟩ := shift_sum L _ (E * elapsed t K) (D * T) S0 hL h0 (by rw [← eT]; exact h1) h2
    (cosCoeff f L) size
  obtain ⟨r1, r2, r3⟩ := smooth_error τ K hK p st v hs hfin hn D L T hL (mul_pos hD hT).le f hf
    eps0 A hinit hA hA0 hA1
  refine ⟨r1, r2, fun i => ?_⟩
  rw [heat_is_series D L T hD hL f hf u hu _ _ (cell_mem L hL i) ⟨hT.le, le_rfl⟩]
  refine (r3 i).trans ?_
  have le (m : Nat) : |cosCoeff f L m| * |schemeFactor d q τ n K m - heatFactor D L T m| ≤
      |cosCoeff f L m| *
        (∏ j ∈ Finset.range K, gain (E * t j / (L/n)^2) (waveK L m * (L/n) / 2) -
          Real.exp (-(E * (waveK L m)^2 * elapsed t K))) +
      |cosCoeff f L m| * |Real.exp (-((waveK L m)^2 * (E * elapsed t K))) -
        Real.exp (-((waveK L m)^2 * (D * T)))| := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have pos := sub_nonneg.mpr (totalGain_close E (L/n) (waveK L m) ((L/n)^2/(2*E)) t K hE hh
      (waveK_nonneg L hL m) (by positivity) t0 hcap half).1
    rw [same m]
    have e1 : heatFactor D L T m = Real.exp (-((waveK L m)^2 * (D * T))) := by
      unfold heatFactor
      congr 1
      ring
    have e2 : (waveK L m)^2 * (E * elapsed t K) = E * (waveK L m)^2 * elapsed t K := by ring
    rw [e1, e2]
    refine (abs_sub_le _ (Real.exp (-(E * (waveK L m)^2 * elapsed t K))) _).trans ?_
    rw [abs_of_nonneg pos]
  have s3 := s1.add g1
  have total := (Summable.of_nonneg_of_le (fun m => by positivity) le s3).tsum_le_tsum le s3
  rw [s1.tsum_add g1] at total
  have mono : 1 + L^2/(E * elapsed t K) ≤ 1 + L^2/S0 := by
    have : L^2/(E * elapsed t K) ≤ L^2/S0 :=
      div_le_div_of_nonneg_left (by positivity) h0 (by rw [← eT]; exact h1)
    linarith
  have s4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mono R0) (sq_nonneg (L/n))
  have eg : gap d q τ K (L/n) D T = |E * elapsed t K - D * T| := by
    unfold gap
    rw [← hEd, eT]
  rw [eg]
  linarith

/-- **For all times at once**, the Phase 5 rate of the program, against any classical solution. -/
theorem program_all_times {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat)
    (hK : (K:ℝ) ≤ 10^13) (p : Params d q) (st : ∀ j, j < K → Step d q (τ j)) (v : Array Float)
    (hs : v.size = n) (hfin : AllFinite n v) (hn : 0 < n) (D L T : ℝ) (hD : 0 < D) (hL : 0 < L)
    (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (B eps0 A : ℝ)
    (hB : ∀ x ∈ Set.Icc 0 L, |deriv (deriv f) x| ≤ B) (u : ℝ → ℝ → ℝ)
    (hu : HeatSolution D L T f u) (hinit : ∀ i : Fin n, |val v i - f (cell (L/n) i)| ≤ eps0)
    (hA : ∀ i : Fin n, |val v i| ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (run d q τ K v).size = n ∧ AllFinite n (run d q τ K v) ∧ ∀ i : Fin n,
      |val (run d q τ K v) i - u (cell (L/n) i) T| ≤
        eps0 + 2 * roughness f L B * Real.sqrt ((L/n)^2/2 + gap d q τ K (L/n) D T) +
          13 * K * A / 2^53 := by
  obtain ⟨r1, r2, r3⟩ := program_smooth τ K hK p st v hs hfin hn D L T hL (mul_nonneg hD.le hT) f
    hf B eps0 A hB hinit hA hA0 hA1
  refine ⟨r1, r2, fun i => ?_⟩
  rw [heat_is_series D L T hD hL f hf u hu _ _ (cell_mem L hL i) ⟨hT, le_rfl⟩]
  exact r3 i

end FluxWitnessP8
