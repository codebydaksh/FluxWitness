import Waves
import WaveSolution
import GeneralBound

/-! **Main theorem of Phase 3.** Error of the running program against the exact solution, for any
number of cells, any diffusivity, any stable timesteps, and any finite sum of cosine waves. -/

set_option autoImplicit false

namespace FluxWitnessP3
open heat_1d.FiniteGrid heat_grid_bridge heat_reference
open FluxWitnessP2 (dec Fin64)

/-- Time covered by the first `K` stored timesteps. -/
noncomputable def storedTime (τ : Nat → Float) (K : Nat) : ℝ := elapsed (fun j => dec (τ j)) K

/-- The library bounds ask for good timesteps at every index: pad with zero after step `K`. -/
theorem padded {d q : Float} (τ : Nat → Float) (K : Nat) (h cap : ℝ) (hq : 0 < dec q)
    (st : ∀ j, j < K → Step d q (τ j)) (hcap0 : 0 ≤ cap) (hcap : ∀ j, j < K → dec (τ j) ≤ cap) :
    ∃ t : Nat → ℝ, (∀ j, 0 ≤ t j) ∧ (∀ j, t j ≤ cap) ∧ (∀ j, 2 * effD d q h * t j ≤ h * h) ∧
      ∀ j, j < K → dec (τ j) = t j := by
  refine ⟨fun j => if j < K then dec (τ j) else 0, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j hj => by simp [hj]⟩ <;> by_cases hj : j < K
  · simpa [hj] using (st j hj).t0
  · simp [hj]
  · simpa [hj] using hcap j hj
  · simpa [hj] using hcap0
  · simpa [hj, effD] using effective_CFL _ _ h _ hq (st j hj).stable
  · simpa [hj] using mul_self_nonneg h

/-- **Error of the program for a finite sum of waves.**

`D`, `L` and `T` are the intended diffusivity, interval length and final time, as real numbers.
The cells have width `L / n`. The error has four parts: the starting values, the method, the
difference between stored and intended parameters, and rounding. Rounding is counted once, however
many waves there are. -/
theorem waves_error {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat) (hK : (K:ℝ) ≤ 10^13)
    (p : Params d q) (st : ∀ j, j < K → Step d q (τ j)) (u : Array Float) (hs : u.size = n)
    (hf : AllFinite n u) (hn : 0 < n) (D L T : ℝ) (hL : 0 < L) (hDT : 0 ≤ D * T)
    (s : Finset Nat) (a : Nat → ℝ) (eps0 cap A : ℝ)
    (hcap0 : 0 ≤ cap) (hcap : ∀ j, j < K → dec (τ j) ≤ cap)
    (hinit : ∀ i : Fin n, |val u i - waveSolution s a D L (cell (L/n) i) 0| ≤ eps0)
    (hA : ∀ i : Fin n, |val u i| ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (run d q τ K u).size = n ∧ AllFinite n (run d q τ K u) ∧ ∀ i : Fin n,
      |val (run d q τ K u) i - waveSolution s a D L (cell (L/n) i) T| ≤
        eps0 +
        ∑ m ∈ s, |a m| * (methodRate (effD d q (L/n)) (L/n) (waveK L m) cap * storedTime τ K) +
        ∑ m ∈ s, |a m| * ((waveK L m)^2 * |effD d q (L/n) * storedTime τ K - D * T|) +
        13 * K * A / 2^53 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have hq : 0 < dec q := lt_of_lt_of_le (by positivity) p.q0
  have hD : 0 ≤ effD d q (L/n) := effectiveDiffusivity_nonnegative _ _ _ p.d0 hq.le
  obtain ⟨hsz, hfin, hround⟩ :=
    run_rounding_simple τ K hK p st u hs hf (L/n) A hh hA hA0 hA1
  refine ⟨hsz, hfin, fun i => ?_⟩
  obtain ⟨t, t0, tcap, tcfl, agree⟩ := padded (d := d) τ K (L/n) cap hq st hcap0 hcap
  have hT : storedTime τ K = elapsed t K := elapsed_congr _ _ K agree
  have hk (m : Nat) (_ : m ∈ s) : waveK L m * ((n:ℝ) * (L/n)) = m * Real.pi := by
    rw [mul_div_cancel₀ _ hn'.ne']
    exact div_mul_cancel₀ _ hL.ne'
  have method := waves_method_error (effD d q (L/n)) (L/n) cap eps0 t s a (waveK L) (val u) hh hD
    hk hcap0 t0 tcap tcfl (fun j => by rw [← waveSolution_initial s a D L]; exact hinit j) K i
  rw [← hT] at method
  have h1 := hround i
  rw [evolve_congr _ _ _ _ _ K agree] at h1
  have tel : 0 ≤ storedTime τ K := by
    rw [hT]
    exact heat_final2.elapsed_nonneg t t0 K
  have shift : |(∑ m ∈ s, a m * profile (effD d q (L/n)) (waveK L m) (cell (L/n) i)
        (storedTime τ K)) - waveSolution s a D L (cell (L/n) i) T| ≤
      ∑ m ∈ s, |a m| * ((waveK L m)^2 * |effD d q (L/n) * storedTime τ K - D * T|) := by
    unfold waveSolution
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (profile_shift _ _ _ _ _ _ (mul_nonneg hD tel) hDT)
      (abs_nonneg _)
  have h2 := abs_sub_le (val (run d q τ K u) i)
    (evolve (effD d q (L/n)) (L/n) t (val u) K i)
    (∑ m ∈ s, a m * profile (effD d q (L/n)) (waveK L m) (cell (L/n) i) (storedTime τ K))
  have h3 := abs_sub_le (val (run d q τ K u) i)
    (∑ m ∈ s, a m * profile (effD d q (L/n)) (waveK L m) (cell (L/n) i) (storedTime τ K))
    (waveSolution s a D L (cell (L/n) i) T)
  linarith

end FluxWitnessP3
