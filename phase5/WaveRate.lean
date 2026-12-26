import SmoothProfile

/-! One bound for the method error of every wave: at most `(k h)² / 2`.

It does not depend on the time, the diffusivity, the timesteps or their number. -/

set_option autoImplicit false

namespace FluxWitnessP5
open heat_1d.FiniteGrid heat_grid_bridge heat_reference FluxWitnessP3
open FluxWitnessP2 (dec Fin64)
open FluxWitnessP4

/-- The explicit bound of Phase 4, with the largest stable timestep `h² / (2D)` as the cap. -/
theorem rate_term (D h k t : ℝ) (hD : 0 < D) (hh : 0 < h) (hk : 0 < k) (small : (k * h)^2 ≤ 2) :
    (D * h^2 * k^4/12 + D^3 * k^6 * (h^2/(2*D))^2/6) * activeTime (D * k^2) (h^2/(2*D)) t ≤
      (k * h)^2/2 := by
  have hl : D * k^2 ≠ 0 := by positivity
  have h1 : activeTime (D * k^2) (h^2/(2*D)) t ≤ 1/(D * k^2) + h^2/(2*D) := by
    unfold activeTime
    rw [ite_eq_right hl]
    exact min_le_right _ _
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  obtain ⟨s, hs⟩ : ∃ s, s = (k * h)^2 := ⟨_, rfl⟩
  have e : (D * h^2 * k^4/12 + D^3 * k^6 * (h^2/(2*D))^2/6) * (1/(D * k^2) + h^2/(2*D)) =
      s/12 + s^2/12 + s^3/48 := by
    rw [hs]
    field_simp
    ring
  have s0 : 0 ≤ s := by rw [hs]; positivity
  rw [e, ← hs]
  rw [← hs] at small
  nlinarith [mul_nonneg s0 (sub_nonneg.mpr small), mul_nonneg (mul_nonneg s0 s0) (sub_nonneg.mpr small)]

/-- **Method error of one wave in exact arithmetic**: at most `(k h)² / 2`, and at most 1. -/
theorem gain_rate (D h k : ℝ) (τ : Nat → ℝ) (K : Nat) (hD : 0 ≤ D) (hh : 0 < h) (hk : 0 ≤ k)
    (h0 : ∀ j, 0 ≤ τ j) (cfl : ∀ j, 2 * D * τ j ≤ h * h) :
    |∏ j ∈ Finset.range K, gain (D * τ j / h^2) (k * h / 2) -
      Real.exp (-(D * k^2 * elapsed τ K))| ≤ min 1 ((k * h)^2/2) := by
  have half (j : Nat) : D * τ j / h^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [cfl j]
  have r0 (j : Nat) : 0 ≤ D * τ j / h^2 := div_nonneg (mul_nonneg hD (h0 j)) (by positivity)
  have el := heat_final2.elapsed_nonneg τ h0 K
  have E0 := Real.exp_pos (-(D * k^2 * elapsed τ K))
  have E1 : Real.exp (-(D * k^2 * elapsed τ K)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ D * k^2 * elapsed τ K := by positivity
    linarith
  have G : 0 ≤ ∏ j ∈ Finset.range K, gain (D * τ j / h^2) (k * h / 2) ∧
      ∏ j ∈ Finset.range K, gain (D * τ j / h^2) (k * h / 2) ≤ 1 := by
    induction K with
    | zero => simp
    | succ K ih =>
      have el' := heat_final2.elapsed_nonneg τ h0 K
      obtain ⟨a0, a1⟩ := ih el' (Real.exp_pos _) (by
        apply Real.exp_le_one_iff.mpr
        have : 0 ≤ D * k^2 * elapsed τ K := by positivity
        linarith)
      obtain ⟨g0, g1⟩ := gain_range (D * τ K / h^2) (k * h / 2) (r0 K) (half K)
      rw [Finset.prod_range_succ]
      exact ⟨mul_nonneg a0 g0, by nlinarith⟩
  have one : |∏ j ∈ Finset.range K, gain (D * τ j / h^2) (k * h / 2) -
      Real.exp (-(D * k^2 * elapsed τ K))| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [G.1, G.2]
  refine le_min one ?_
  by_cases small : (k * h)^2 ≤ 2
  swap
  · linarith
  rcases hD.eq_or_lt with hD0 | hDp
  · subst hD0
    simp only [zero_mul, zero_div, gain, damp, mul_zero, sub_zero, neg_zero, Real.exp_zero]
    norm_num
    positivity
  rcases hk.eq_or_lt with hk0 | hkp
  · subst hk0
    simp [gain, damp]
  have hcap (j : Nat) : τ j ≤ h^2/(2*D) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [cfl j]
  obtain ⟨c1, c2⟩ := totalGain_close D h k (h^2/(2*D)) τ K hD hh hk (by positivity) h0 hcap half
  rw [abs_of_nonneg (sub_nonneg.mpr c1)]
  exact c2.trans (rate_term D h k _ hDp hh hkp small)

/-- **Method error of one wave for the stored parameters of the program.** The extra part is the gap
between the stored and the intended value of diffusivity times time. -/
theorem factor_rate {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat) (p : Params d q)
    (st : ∀ j, j < K → Step d q (τ j)) (hn : 0 < n) (D L T : ℝ) (hL : 0 < L)
    (hDT : 0 ≤ D * T) (m : Nat) :
    |schemeFactor d q τ n K m - heatFactor D L T m| ≤
      min 1 ((waveK L m)^2 * ((L/n)^2/2 + |effD d q (L/n) * storedTime τ K - D * T|)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have hq : 0 < dec q := lt_of_lt_of_le (by positivity) p.q0
  have hD : 0 ≤ effD d q (L/n) := effectiveDiffusivity_nonnegative _ _ _ p.d0 hq.le
  have hk : 0 ≤ waveK L m := by
    unfold waveK
    positivity
  obtain ⟨t, t0, -, tcfl, agree⟩ := padded (d := d) τ K (L/n) (2^200) hq st (by positivity)
    (fun j hj => (st j hj).t1)
  have hT : storedTime τ K = elapsed t K := elapsed_congr _ _ K agree
  have conv (x : ℝ) : effD d q (L/n) * x / (L/n)^2 = dec d * x / dec q := by
    unfold effD effectiveDiffusivity
    field_simp
  have angle : waveK L m * (L/n) / 2 = m * Real.pi / (2 * n) := by
    unfold waveK
    field_simp
  have same : schemeFactor d q τ n K m =
      ∏ j ∈ Finset.range K, gain (effD d q (L/n) * t j / (L/n)^2) (waveK L m * (L/n) / 2) := by
    unfold schemeFactor totalGain
    refine Finset.prod_congr rfl fun j hj => ?_
    dsimp only
    rw [conv, angle, agree j (Finset.mem_range.mp hj)]
  have base := gain_rate (effD d q (L/n)) (L/n) (waveK L m) t K hD hh hk t0 tcfl
  rw [← same, ← hT] at base
  have ratio (j : Nat) (hj : j < K) :
      0 ≤ dec d * dec (τ j) / dec q ∧ dec d * dec (τ j) / dec q ≤ 1/2 := by
    constructor
    · exact div_nonneg (mul_nonneg p.d0 (st j hj).t0) hq.le
    · rw [div_le_iff₀ hq]
      linarith [(st j hj).stable]
  obtain ⟨g0, g1⟩ := totalGain_range (dec d) (dec q) (fun j => dec (τ j)) n m K ratio
  have e0 : 0 ≤ heatFactor D L T m := (Real.exp_pos _).le
  have e1 : heatFactor D L T m ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg (sq_nonneg (waveK L m)) hDT]
  refine le_min ?_ ?_
  · unfold schemeFactor
    rw [abs_le]
    constructor <;> linarith
  have shift := profile_shift (effD d q (L/n)) D (waveK L m) 0 (storedTime τ K) T
    (mul_nonneg hD (by rw [hT]; exact heat_final2.elapsed_nonneg t t0 K)) hDT
  unfold profile at shift
  rw [mul_zero, Real.cos_zero, mul_one, mul_one] at shift
  have e : -effD d q (L/n) * (waveK L m)^2 * storedTime τ K =
      -(effD d q (L/n) * (waveK L m)^2 * storedTime τ K) := by ring
  rw [e] at shift
  have h1 := abs_sub_le (schemeFactor d q τ n K m)
    (Real.exp (-(effD d q (L/n) * (waveK L m)^2 * storedTime τ K))) (heatFactor D L T m)
  have h2 := base.trans (min_le_right _ _)
  unfold heatFactor at h1 ⊢
  rw [mul_add]
  have h3 : (waveK L m * (L/n))^2/2 = (waveK L m)^2 * ((L/n)^2/2) := by ring
  linarith

end FluxWitnessP5
