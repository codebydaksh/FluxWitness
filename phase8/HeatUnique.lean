import ProgramRate
import Mathlib.Analysis.Calculus.DerivativeTest

/-! The exact solution of the heat problem is unique.

Everything before this file compares the program with one solution, the cosine series. Here every
classical solution is shown to be that series, by the maximum principle. -/

set_option autoImplicit false

namespace FluxWitnessP8
open Set Filter Topology
open heat_reference FluxWitnessP3 FluxWitnessP4 FluxWitnessP5

/-- `u x t` is a classical solution of `u_t = D u_xx` on `[0, L] × [0, T]` with starting profile `f`
and zero slope at both ends.

It is continuous up to the start and the ends. The derivatives are only needed after the start. The
time derivative at `T` is one-sided, and so are the slopes at the two ends. -/
structure HeatSolution (D L T : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 L ×ˢ Icc 0 T)
  start : ∀ x ∈ Icc 0 L, u x 0 = f x
  heat : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioc 0 T, ∃ (ux : ℝ → ℝ) (uxx : ℝ),
    (∀ᶠ y in 𝓝 x, HasDerivAt (fun z => u z t) (ux y) y) ∧ HasDerivAt ux uxx x ∧
      HasDerivWithinAt (fun s => u x s) (D * uxx) (Icc 0 T) t
  left : ∀ t ∈ Ioc 0 T, HasDerivWithinAt (fun z => u z t) 0 (Icc 0 L) 0
  right : ∀ t ∈ Ioc 0 T, HasDerivWithinAt (fun z => u z t) 0 (Icc 0 L) L

/-- If the largest value is at the right end, the slope there is not negative. -/
theorem slope_right (g : ℝ → ℝ) (a b s : ℝ) (hab : a < b) (hd : HasDerivWithinAt g s (Icc a b) b)
    (hm : ∀ y ∈ Icc a b, g y ≤ g b) : 0 ≤ s := by
  have h1 : HasDerivWithinAt g s (Ico a b) b := hd.mono Ico_subset_Icc_self
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
  have : (𝓝[Ico a b] b).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hab]
    infer_instance
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hm y (Ico_subset_Icc_self hy)]) (by linarith [hy.2])

/-- If the largest value is at the left end, the slope there is not positive. -/
theorem slope_left (g : ℝ → ℝ) (a b s : ℝ) (hab : a < b) (hd : HasDerivWithinAt g s (Icc a b) a)
    (hm : ∀ y ∈ Icc a b, g y ≤ g a) : s ≤ 0 := by
  have h1 : HasDerivWithinAt g s (Ioc a b) a := hd.mono Ioc_subset_Icc_self
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
  have : (𝓝[Ioc a b] a).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hab]
    infer_instance
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hm y (Ioc_subset_Icc_self hy)])
    (by linarith [hy.1])

/-- At an interior maximum the second derivative is not positive. -/
theorem curvature_at_max (g g1 : ℝ → ℝ) (x c : ℝ) (h1 : ∀ᶠ y in 𝓝 x, HasDerivAt g (g1 y) y)
    (h2 : HasDerivAt g1 c x) (hm : IsLocalMax g x) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have e1 : deriv g =ᶠ[𝓝 x] g1 := h1.mono fun y hy => hy.deriv
  have e2 : deriv (deriv g) x = c := by rw [e1.deriv_eq, h2.deriv]
  have hmin : IsLocalMin g x := isLocalMin_of_deriv_deriv_pos (by rw [e2]; exact hc)
    hm.deriv_eq_zero h1.self_of_nhds.continuousAt
  have flat : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [hm, hmin] with y a b using le_antisymm a b
  have e3 : deriv g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [flat.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq]
    simp
  rw [e3.deriv_eq] at e2
  simp at e2
  linarith

/-- One side of uniqueness: a solution is not above another one with the same start. -/
theorem heat_le (D L T : ℝ) (hD : 0 ≤ D) (hL : 0 < L) (f : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (hu : HeatSolution D L T f u) (hv : HeatSolution D L T f v) (x t : ℝ) (hx : x ∈ Icc 0 L)
    (ht : t ∈ Icc 0 T) : u x t ≤ v x t := by
  have key (ε : ℝ) (hε : 0 < ε) : u x t - v x t ≤ ε * (L^2 + (2 * D + 1) * T) := by
    obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ → ℝ, w = fun y s =>
      u y s - v y s - ε * ((y - L/2)^2 + (2 * D + 1) * s) := ⟨_, rfl⟩
    have T0 : 0 ≤ T := ht.1.trans ht.2
    have cw : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Icc 0 L ×ˢ Icc 0 T) := by
      rw [hw]
      exact (hu.cont.sub hv.cont).sub (by fun_prop)
    obtain ⟨⟨y, s⟩, ⟨hy, hs⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(x, t), hx, ht⟩ cw
    have mx (y' s' : ℝ) (h1 : y' ∈ Icc 0 L) (h2 : s' ∈ Icc 0 T) : w y' s' ≤ w y s :=
      hmax (show (y', s') ∈ Icc 0 L ×ˢ Icc 0 T from ⟨h1, h2⟩)
    dsimp only at hy hs
    have s0 : s = 0 := by
      by_contra hne
      have sp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
      have hs' : s ∈ Ioc 0 T := ⟨sp, hs.2⟩
      have quad (z : ℝ) : HasDerivAt (fun y => ε * ((y - L/2)^2 + (2 * D + 1) * s))
          (ε * (2 * (z - L/2))) z := by
        have h := ((((hasDerivAt_id' z).sub_const (L/2)).fun_pow 2).add_const
          ((2 * D + 1) * s)).const_mul ε
        exact h.congr_deriv (by push_cast; ring)
      rcases hy.1.eq_or_lt with h0 | h0
      · -- left end
        have h1 := ((hu.left s hs').fun_sub (hv.left s hs')).fun_sub (quad 0).hasDerivWithinAt
        have h2 := slope_left (fun y => w y s) 0 L _ hL (by rw [hw]; exact h1)
          (fun z hz => by rw [h0]; exact mx z s hz hs)
        nlinarith [mul_pos hε hL]
      rcases hy.2.eq_or_lt with h3 | h3
      · have h1 := ((hu.right s hs').fun_sub (hv.right s hs')).fun_sub (quad L).hasDerivWithinAt
        have h2 := slope_right (fun y => w y s) 0 L _ hL (by rw [hw]; exact h1)
          (fun z hz => by rw [← h3]; exact mx z s hz hs)
        nlinarith [mul_pos hε hL]
      obtain ⟨ux, uxx, a1, a2, a3⟩ := hu.heat y ⟨h0, h3⟩ s hs'
      obtain ⟨vx, vxx, b1, b2, b3⟩ := hv.heat y ⟨h0, h3⟩ s hs'
      have c1 : ∀ᶠ z in 𝓝 y, HasDerivAt (fun z => w z s) (ux z - vx z - ε * (2 * (z - L/2))) z := by
        filter_upwards [a1, b1] with z h1 h2
        rw [hw]
        exact (h1.fun_sub h2).fun_sub (quad z)
      have c2 : HasDerivAt (fun z => ux z - vx z - ε * (2 * (z - L/2))) (uxx - vxx - ε * 2) y := by
        have h := (((hasDerivAt_id' y).sub_const (L/2)).const_mul 2).const_mul ε
        exact (a2.fun_sub b2).fun_sub (h.congr_deriv (by ring))
      have lm : IsLocalMax (fun z => w z s) y := by
        filter_upwards [Icc_mem_nhds h0 h3] with z hz using mx z s hz hs
      have curv := curvature_at_max _ _ y _ c1 c2 lm
      have c3 : HasDerivWithinAt (fun r => w y r)
          (D * uxx - D * vxx - ε * (2 * D + 1)) (Icc 0 s) s := by
        have h := (((hasDerivAt_id' s).const_mul (2 * D + 1)).const_add ((y - L/2)^2)).const_mul ε
        rw [hw]
        exact ((a3.fun_sub b3).fun_sub
          (h.congr_deriv (by ring) : HasDerivAt _ (ε * (2 * D + 1)) s).hasDerivWithinAt).mono
            (Icc_subset_Icc_right hs.2)
      have h4 := slope_right (fun r => w y r) 0 s _ sp c3
        (fun r hr => mx y r hy ⟨hr.1, hr.2.trans hs.2⟩)
      nlinarith [mul_le_mul_of_nonneg_left curv hD]
    subst s0
    have h5 := mx x t hx ht
    rw [hw] at h5
    dsimp only at h5
    rw [hu.start y hy, hv.start y hy] at h5
    have h6 : (x - L/2)^2 ≤ L^2 := by nlinarith [hx.1, hx.2]
    have h7 : (2 * D + 1) * t ≤ (2 * D + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by linarith)
    have h8 := mul_le_mul_of_nonneg_left (add_le_add h6 h7) hε.le
    have h9 : 0 ≤ ε * (y - L/2)^2 := by positivity
    linarith
  have C0 : 0 ≤ L^2 + (2 * D + 1) * T := by
    have : 0 ≤ T := ht.1.trans ht.2
    positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h := key (δ / (L^2 + (2 * D + 1) * T + 1)) (by positivity)
  have h2 : δ / (L^2 + (2 * D + 1) * T + 1) * (L^2 + (2 * D + 1) * T) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Uniqueness.** Two classical solutions with the same starting profile are equal. -/
theorem heat_unique (D L T : ℝ) (hD : 0 ≤ D) (hL : 0 < L) (f : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (hu : HeatSolution D L T f u) (hv : HeatSolution D L T f v) (x t : ℝ) (hx : x ∈ Icc 0 L)
    (ht : t ∈ Icc 0 T) : u x t = v x t :=
  le_antisymm (heat_le D L T hD hL f u v hu hv x t hx ht)
    (heat_le D L T hD hL f v u hv hu x t hx ht)

/-- Every absolutely convergent cosine series gives a classical solution. -/
theorem series_solves (D L T : ℝ) (hD : 0 < D) (hL : 0 < L) (a : Nat → ℝ)
    (ha : Summable fun m => |a m|) :
    HeatSolution D L T (fun x => ∑' m, a m * Real.cos (waveK L m * x)) (cosineSeries a D L) := by
  have slope (x t : ℝ) (ht : 0 < t) := series_slope a ha D L x t hD ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (cosineSeries_continuous _ ha D L hD.le).mono fun p hp => hp.2.1
  · intro x _
    exact cosineSeries_initial a D L x
  · intro x _ t ht
    refine ⟨_, _, Eventually.of_forall fun y => slope y t ht.1,
      series_curvature a ha D L x t hD ht.1, ?_⟩
    refine ((series_time a ha D L x t hD ht.1).congr_deriv ?_).hasDerivWithinAt
    rw [← tsum_mul_left]
    exact tsum_congr fun m => by ring
  · intro t ht
    have h := (slope 0 t ht.1).differentiableAt.hasDerivAt
    rw [(cosineSeries_boundary _ ha D L t hD ht.1 hL.ne').1] at h
    exact h.hasDerivWithinAt
  · intro t ht
    have h := (slope L t ht.1).differentiableAt.hasDerivAt
    rw [(cosineSeries_boundary _ ha D L t hD ht.1 hL.ne').2] at h
    exact h.hasDerivWithinAt

/-- **Existence.** For a `C²` profile the cosine series is a classical solution. -/
theorem heat_exists (D L T : ℝ) (hD : 0 < D) (hL : 0 < L) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    HeatSolution D L T f (cosineSeries (cosCoeff f L) D L) := by
  have h := series_solves D L T hD hL (cosCoeff f L) (cosCoeff_summable f hf L hL)
  exact { h with
    start := fun x hx => (h.start x hx).trans (cosCoeff_hasSum f hf L hL _ hx.1 hx.2).tsum_eq }

/-- Every classical solution is the cosine series. -/
theorem heat_is_series (D L T : ℝ) (hD : 0 < D) (hL : 0 < L) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (u : ℝ → ℝ → ℝ) (hu : HeatSolution D L T f u) (x t : ℝ) (hx : x ∈ Icc 0 L)
    (ht : t ∈ Icc 0 T) : u x t = cosineSeries (cosCoeff f L) D L x t :=
  heat_unique D L T hD.le hL f u _ hu (heat_exists D L T hD hL f hf) x t hx ht

end FluxWitnessP8
