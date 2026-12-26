import SchemeRate

/-! Explicit total error rates for the floating-point program.

`gap` is the difference between stored and intended diffusivity times time. The rounding part grows
with the number of steps, so in fixed precision the bound does not go to zero. -/

set_option autoImplicit false

namespace FluxWitnessP5
open heat_1d.FiniteGrid heat_grid_bridge heat_reference FluxWitnessP3
open FluxWitnessP2 (dec Fin64)
open FluxWitnessP4

/-- How far the stored parameters miss the intended diffusivity times time. -/
noncomputable def gap (d q : Float) (τ : Nat → Float) (K : Nat) (h D T : ℝ) : ℝ :=
  |effD d q h * storedTime τ K - D * T|

/-- **The program, second order.** For a cosine series with finite `∑ |a_m| k_m²`. -/
theorem program_second_order {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat)
    (hK : (K:ℝ) ≤ 10^13) (p : Params d q) (st : ∀ j, j < K → Step d q (τ j)) (u : Array Float)
    (hs : u.size = n) (hfin : AllFinite n u) (hn : 0 < n) (D L T : ℝ) (hL : 0 < L)
    (hDT : 0 ≤ D * T) (a : Nat → ℝ) (ha : Summable fun m => |a m|)
    (hb : Summable fun m => |a m| * (waveK L m)^2) (eps0 A : ℝ)
    (hinit : ∀ i : Fin n, |val u i - cosineSeries a D L (cell (L/n) i) 0| ≤ eps0)
    (hA : ∀ i : Fin n, |val u i| ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (run d q τ K u).size = n ∧ AllFinite n (run d q τ K u) ∧ ∀ i : Fin n,
      |val (run d q τ K u) i - cosineSeries a D L (cell (L/n) i) T| ≤
        eps0 + ((L/n)^2/2 + gap d q τ K (L/n) D T) * ∑' m, |a m| * (waveK L m)^2 +
          13 * K * A / 2^53 := by
  obtain ⟨h1, h2, h3⟩ := series_error τ K hK p st u hs hfin hn D L T hL hDT a ha eps0 A hinit hA
    hA0 hA1
  refine ⟨h1, h2, fun i => (h3 i).trans ?_⟩
  have g0 : 0 ≤ gap d q τ K (L/n) D T := abs_nonneg _
  have w := weighted_summable a ha L ((L/n)^2/2 + gap d q τ K (L/n) D T) (by positivity)
  have le (m : Nat) : |a m| * |schemeFactor d q τ n K m - heatFactor D L T m| ≤
      |a m| * min 1 ((waveK L m)^2 * ((L/n)^2/2 + gap d q τ K (L/n) D T)) :=
    mul_le_mul_of_nonneg_left (factor_rate τ K p st hn D L T hL hDT m) (abs_nonneg _)
  have s1 := (Summable.of_nonneg_of_le (fun m => by positivity) le w).tsum_le_tsum le w
  have s2 := sum_second_order a ha L ((L/n)^2/2 + gap d q τ K (L/n) D T) (by positivity) hb
  linarith

/-- **The program, every `C²` profile, with an explicit constant.** -/
theorem program_smooth {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat) (hK : (K:ℝ) ≤ 10^13)
    (p : Params d q) (st : ∀ j, j < K → Step d q (τ j)) (u : Array Float) (hs : u.size = n)
    (hfin : AllFinite n u) (hn : 0 < n) (D L T : ℝ) (hL : 0 < L) (hDT : 0 ≤ D * T)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (B eps0 A : ℝ)
    (hB : ∀ x ∈ Set.Icc 0 L, |deriv (deriv f) x| ≤ B)
    (hinit : ∀ i : Fin n, |val u i - f (cell (L/n) i)| ≤ eps0)
    (hA : ∀ i : Fin n, |val u i| ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (run d q τ K u).size = n ∧ AllFinite n (run d q τ K u) ∧ ∀ i : Fin n,
      |val (run d q τ K u) i - cosineSeries (cosCoeff f L) D L (cell (L/n) i) T| ≤
        eps0 + 2 * roughness f L B * Real.sqrt ((L/n)^2/2 + gap d q τ K (L/n) D T) +
          13 * K * A / 2^53 := by
  obtain ⟨h1, h2, h3⟩ := smooth_error τ K hK p st u hs hfin hn D L T hL hDT f hf eps0 A hinit hA
    hA0 hA1
  refine ⟨h1, h2, fun i => (h3 i).trans ?_⟩
  have g0 : 0 ≤ gap d q τ K (L/n) D T := abs_nonneg _
  have w := weighted_summable (cosCoeff f L) (cosCoeff_summable f hf L hL) L
    ((L/n)^2/2 + gap d q τ K (L/n) D T) (by positivity)
  have le (m : Nat) : |cosCoeff f L m| * |schemeFactor d q τ n K m - heatFactor D L T m| ≤
      |cosCoeff f L m| * min 1 ((waveK L m)^2 * ((L/n)^2/2 + gap d q τ K (L/n) D T)) :=
    mul_le_mul_of_nonneg_left (factor_rate τ K p st hn D L T hL hDT m) (abs_nonneg _)
  have s1 := (Summable.of_nonneg_of_le (fun m => by positivity) le w).tsum_le_tsum le w
  have s2 := sum_smooth f hf L B ((L/n)^2/2 + gap d q τ K (L/n) D T) hL (by positivity) hB
  linarith

end FluxWitnessP5
