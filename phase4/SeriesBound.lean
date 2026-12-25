import CosineSeries
import GainBounds

/-! **Main theorem.** The program against the exact solution, for a starting profile that is any
absolutely convergent cosine series, finite or infinite.

The method error is exact for each wave: the factor of the scheme minus the factor of the heat
equation. Both lie between 0 and 1, so high waves can never make the bound blow up. -/

set_option autoImplicit false

namespace FluxWitnessP4
open heat_1d.FiniteGrid heat_grid_bridge heat_reference FluxWitnessP3
open FluxWitnessP2 (dec Fin64)

/-- Factor of wave `m` in the exact scheme after `K` steps, from the stored parameters. -/
noncomputable def schemeFactor (d q : Float) (τ : Nat → Float) (n K m : Nat) : ℝ :=
  totalGain (dec d) (dec q) (fun j => dec (τ j)) n m K

/-- Factor of wave `m` in the heat equation at time `T`. -/
noncomputable def heatFactor (D L T : ℝ) (m : Nat) : ℝ := Real.exp (-D * (waveK L m)^2 * T)

theorem euler_hasSum {n : Nat} (D dt h : ℝ) (f : Nat → Fin n → ℝ) (g : Fin n → ℝ)
    (hf : ∀ i, HasSum (fun m => f m i) (g i)) (i : Fin n) :
    HasSum (fun m => heat_1d.FiniteGrid.euler D dt h (f m) i)
      (heat_1d.FiniteGrid.euler D dt h g i) := by
  have h1 := (((hf (left i)).sub ((hf i).mul_left 2)).add (hf (right i))).mul_left (D * dt / (h * h))
  have h2 := (hf i).add h1
  convert h2 using 1
  · funext m
    simp only [heat_1d.FiniteGrid.euler, heat_1d.discreteSecondDeriv]
    ring
  · simp only [heat_1d.FiniteGrid.euler, heat_1d.discreteSecondDeriv]
    ring

theorem heun_hasSum {n : Nat} (D dt h : ℝ) (f : Nat → Fin n → ℝ) (g : Fin n → ℝ)
    (hf : ∀ i, HasSum (fun m => f m i) (g i)) (i : Fin n) :
    HasSum (fun m => heat_1d.FiniteGrid.heun D dt h (f m) i)
      (heat_1d.FiniteGrid.heun D dt h g i) := by
  have h1 := euler_hasSum D dt h _ _ (euler_hasSum D dt h f g hf) i
  exact ((hf i).add h1).div_const 2

/-- The exact scheme applied to a convergent series is the series of the exact schemes. -/
theorem evolve_hasSum {n : Nat} (D h : ℝ) (dt : Nat → ℝ) (f : Nat → Fin n → ℝ) (g : Fin n → ℝ)
    (hf : ∀ i, HasSum (fun m => f m i) (g i)) (K : Nat) :
    ∀ i, HasSum (fun m => evolve D h dt (f m) K i) (evolve D h dt g K i) := by
  induction K with
  | zero => exact hf
  | succ K ih => exact heun_hasSum D (dt K) h _ _ ih

/-- The value of wave `m` at a cell centre, in terms of `wave`. -/
theorem cos_cell {n : Nat} (L : ℝ) (hL : 0 < L) (m : Nat) (i : Fin n) :
    Real.cos (waveK L m * cell (L/n) i) = wave n m i := by
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact_mod_cast this.ne'
  unfold waveK cell wave
  congr 1
  field_simp

/-- **Error of the program for any absolutely convergent cosine series.**

`D`, `L` and `T` are the intended diffusivity, length and final time. The error has three parts:
the starting values, the exact method error of each wave, and rounding. The difference between
stored and intended parameters is inside the second part. -/
theorem series_error {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat) (hK : (K:ℝ) ≤ 10^13)
    (p : Params d q) (st : ∀ j, j < K → Step d q (τ j)) (u : Array Float) (hs : u.size = n)
    (hf : AllFinite n u) (hn : 0 < n) (D L T : ℝ) (hL : 0 < L) (hDT : 0 ≤ D * T)
    (a : Nat → ℝ) (ha : Summable fun m => |a m|) (eps0 A : ℝ)
    (hinit : ∀ i : Fin n, |val u i - cosineSeries a D L (cell (L/n) i) 0| ≤ eps0)
    (hA : ∀ i : Fin n, |val u i| ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (run d q τ K u).size = n ∧ AllFinite n (run d q τ K u) ∧ ∀ i : Fin n,
      |val (run d q τ K u) i - cosineSeries a D L (cell (L/n) i) T| ≤
        eps0 + ∑' m, |a m| * |schemeFactor d q τ n K m - heatFactor D L T m| +
          13 * K * A / 2^53 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have hq : 0 < dec q := lt_of_lt_of_le (by positivity) p.q0
  have hD : 0 ≤ effD d q (L/n) := effectiveDiffusivity_nonnegative _ _ _ p.d0 hq.le
  obtain ⟨hsz, hfin, hround⟩ :=
    run_rounding_simple τ K hK p st u hs hf (L/n) A hh hA hA0 hA1
  refine ⟨hsz, hfin, fun i => ?_⟩
  -- pad the timesteps with zero after step K
  obtain ⟨cap, hcap0, hcap⟩ : ∃ cap : ℝ, 0 ≤ cap ∧ ∀ j, j < K → dec (τ j) ≤ cap :=
    ⟨2^200, by positivity, fun j hj => (st j hj).t1⟩
  obtain ⟨t, t0, -, tcfl, agree⟩ := padded (d := d) τ K (L/n) cap hq st hcap0 hcap
  -- the starting profile, wave by wave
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
  have start := evolve_start (effD d q (L/n)) (L/n) eps0 t (val u)
    (fun j => cosineSeries a D L (cell (L/n) j) 0) hh hD t0 tcfl hinit K i
  -- the exact scheme acts on each wave by its factor
  have sameG (m : Nat) : totalGain (dec d) (dec q) t n m K = schemeFactor d q τ n K m := by
    unfold schemeFactor totalGain
    exact Finset.prod_congr rfl fun j hj => by
      dsimp only
      rw [agree j (Finset.mem_range.mp hj)]
  have evolved := evolve_hasSum (effD d q (L/n)) (L/n) t (fun m (j : Fin n) => a m * wave n m j)
    _ hstart K i
  have ewave (m : Nat) : evolve (effD d q (L/n)) (L/n) t (fun j : Fin n => a m * wave n m j) K i =
      a m * (schemeFactor d q τ n K m * wave n m i) := by
    have h1 := evolve_linear (effD d q (L/n)) (L/n) (a m) t (wave n m) (fun _ : Fin n => 0) K
    simp only [add_zero] at h1
    have h2 := congrFun h1 i
    rw [evolve_zero] at h2
    rw [h2, add_zero]
    unfold effD
    rw [evolve_wave (dec d) (dec q) (L/n) t hh.ne' hq.ne' m K, sameG]
  simp only [ewave] at evolved
  have exactSum : HasSum (fun m => a m * (heatFactor D L T m * wave n m i))
      (cosineSeries a D L (cell (L/n) i) T) := by
    have h1 := (term_summable a ha D L (cell (L/n) i) T hDT).hasSum
    have e : (fun m => a m * profile D (waveK L m) (cell (L/n) i) T) =
        fun m => a m * (heatFactor D L T m * wave n m i) := by
      funext m
      rw [← cos_cell L hL]
      rfl
    rw [e] at h1
    unfold cosineSeries
    rw [e]
    exact h1
  have ratio (j : Nat) (hj : j < K) :
      0 ≤ dec d * dec (τ j) / dec q ∧ dec d * dec (τ j) / dec q ≤ 1/2 := by
    constructor
    · exact div_nonneg (mul_nonneg p.d0 (st j hj).t0) hq.le
    · rw [div_le_iff₀ hq]
      linarith [(st j hj).stable]
  have factorSmall (m : Nat) : |schemeFactor d q τ n K m - heatFactor D L T m| ≤ 1 := by
    obtain ⟨g0, g1⟩ := totalGain_range (dec d) (dec q) (fun j => dec (τ j)) n m K ratio
    have e0 : 0 ≤ heatFactor D L T m := (Real.exp_pos _).le
    have e1 : heatFactor D L T m ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [mul_nonneg (sq_nonneg (waveK L m)) hDT]
    unfold schemeFactor
    rw [abs_le]
    constructor <;> linarith
  have total : Summable fun m => |a m| * |schemeFactor d q τ n K m - heatFactor D L T m| :=
    Summable.of_nonneg_of_le (fun m => by positivity)
      (fun m => mul_le_of_le_one_right (abs_nonneg _) (factorSmall m)) ha
  have method : |evolve (effD d q (L/n)) (L/n) t
      (fun j => cosineSeries a D L (cell (L/n) j) 0) K i -
        cosineSeries a D L (cell (L/n) i) T| ≤
      ∑' m, |a m| * |schemeFactor d q τ n K m - heatFactor D L T m| := by
    have hd := evolved.sub exactSum
    rw [← hd.tsum_eq, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded total.hasSum fun m => ?_
    rw [Real.norm_eq_abs, show a m * (schemeFactor d q τ n K m * wave n m i) -
      a m * (heatFactor D L T m * wave n m i) =
      a m * ((schemeFactor d q τ n K m - heatFactor D L T m) * wave n m i) by ring,
      abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (abs_nonneg _)
  have h1 := hround i
  rw [evolve_congr _ _ _ _ _ K agree] at h1
  have h2 := abs_sub_le (val (run d q τ K u) i)
    (evolve (effD d q (L/n)) (L/n) t (val u) K i)
    (evolve (effD d q (L/n)) (L/n) t (fun j => cosineSeries a D L (cell (L/n) j) 0) K i)
  have h3 := abs_sub_le (val (run d q τ K u) i)
    (evolve (effD d q (L/n)) (L/n) t (fun j => cosineSeries a D L (cell (L/n) j) 0) K i)
    (cosineSeries a D L (cell (L/n) i) T)
  linarith

/-- **Explicit size of the method error of wave `m`**, with the intended parameters.

`D'` is the diffusivity the scheme sees and `t` the sum of the stored timesteps. The first part has
order `h²` and `c²` and is multiplied by at most `1/(D' k²) + c`, not by the whole time. The second
part is the gap between stored and intended values. -/
theorem factor_error {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat) (p : Params d q)
    (st : ∀ j, j < K → Step d q (τ j)) (hn : 0 < n) (D L T cap : ℝ) (hL : 0 < L)
    (hDT : 0 ≤ D * T) (hcap0 : 0 ≤ cap) (hcap : ∀ j, j < K → dec (τ j) ≤ cap) (m : Nat) :
    |schemeFactor d q τ n K m - heatFactor D L T m| ≤
      ((effD d q (L/n)) * (L/n)^2 * (waveK L m)^4/12 +
        (effD d q (L/n))^3 * (waveK L m)^6 * cap^2/6) *
          activeTime (effD d q (L/n) * (waveK L m)^2) cap (storedTime τ K) +
        (waveK L m)^2 * |effD d q (L/n) * storedTime τ K - D * T| := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have hq : 0 < dec q := lt_of_lt_of_le (by positivity) p.q0
  have hD : 0 ≤ effD d q (L/n) := effectiveDiffusivity_nonnegative _ _ _ p.d0 hq.le
  have hk : 0 ≤ waveK L m := by
    unfold waveK
    positivity
  obtain ⟨t, t0, tcap, tcfl, agree⟩ := padded (d := d) τ K (L/n) cap hq st hcap0 hcap
  have hT : storedTime τ K = elapsed t K := elapsed_congr _ _ K agree
  have tel : 0 ≤ elapsed t K := heat_final2.elapsed_nonneg t t0 K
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
  have half (j : Nat) : effD d q (L/n) * t j / (L/n)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [tcfl j]
  obtain ⟨c1, c2⟩ := totalGain_close (effD d q (L/n)) (L/n) (waveK L m) cap t K hD hh hk hcap0
    t0 tcap half
  rw [← same, ← hT] at c1 c2
  have shift := profile_shift (effD d q (L/n)) D (waveK L m) 0 (storedTime τ K) T
    (mul_nonneg hD (by rw [hT]; exact tel)) hDT
  unfold profile at shift
  rw [mul_zero, Real.cos_zero, mul_one, mul_one] at shift
  have e : -effD d q (L/n) * (waveK L m)^2 * storedTime τ K =
      -(effD d q (L/n) * (waveK L m)^2 * storedTime τ K) := by ring
  rw [e] at shift
  have h1 := abs_sub_le (schemeFactor d q τ n K m)
    (Real.exp (-(effD d q (L/n) * (waveK L m)^2 * storedTime τ K))) (heatFactor D L T m)
  rw [abs_of_nonneg (sub_nonneg.mpr c1)] at h1
  unfold heatFactor at h1 ⊢
  linarith

end FluxWitnessP4
