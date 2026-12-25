import WavesBound
import Benchmark400

/-! The Phase 2 grid (400 cells, 223 steps, width 6, diffusivity 1/100, time 1) with any finite sum
of cosine waves, and the Phase 2 result as the case of a constant and one wave. -/

set_option autoImplicit false

namespace FluxWitnessP3
open heat_1d.FiniteGrid heat_grid_bridge heat_reference heat_rounding FluxWitness400
open FluxWitnessP2 (dec Fin64 startValues exactSolution)

theorem effD_exact : effD 0.01 (_root_.dx * _root_.dx) (6/(400 : Nat)) =
    storedD * (6/400) * (6/400) / storedQ := by
  unfold effD effectiveDiffusivity
  rw [FluxWitnessP2.diffusivity_ok.2, FluxWitnessP2.dxsq_ok.2]
  norm_num

theorem storedTime400 : storedTime (fun _ => _root_.dt) 223 = 223 * stepTime := by
  unfold storedTime
  rw [heat_benchmark.elapsed_const, FluxWitnessP2.dt_ok.2]
  norm_num

/-- Stored and intended parameters differ by less than `10⁻¹⁸` in `D T`. -/
theorem drift400 : |effD 0.01 (_root_.dx * _root_.dx) (6/(400 : Nat)) *
    storedTime (fun _ => _root_.dt) 223 - 1/100 * 1| ≤ 1/10^18 := by
  rw [effD_exact, storedTime400, abs_le]
  constructor <;> norm_num [storedD, storedQ, stepTime]

/-- Method error over the whole run for wave `m`. It grows like `m⁴`, with a small `m⁶` part. -/
theorem method400_wave (m : Nat) :
    methodRate (effD 0.01 (_root_.dx * _root_.dx) (6/(400 : Nat))) (6/(400 : Nat)) (waveK 6 m)
      stepTime * storedTime (fun _ => _root_.dt) 223 ≤
        14094/10^12 * (m:ℝ)^4 + 7/10^13 * (m:ℝ)^6 := by
  obtain ⟨D, hD⟩ : ∃ D, D = effD 0.01 (_root_.dx * _root_.dx) (6/(400 : Nat)) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by
    rw [hD, effD_exact]
    norm_num [storedD, storedQ]
  have D1 : D ≤ 1000001/10^8 := by
    rw [hD, effD_exact]
    norm_num [storedD, storedQ]
  have hpi : Real.pi ≤ 31416/10000 := by
    have h := Real.pi_lt_d4
    norm_num at h ⊢
    linarith
  have k0 : 0 ≤ waveK 6 m := by
    unfold waveK
    positivity
  have k1 : waveK 6 m ≤ 5236/10000 * m := by
    unfold waveK
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg (α := ℝ) m)]
  have t0 : 0 ≤ stepTime := by norm_num [stepTime]
  have t1 : stepTime ≤ 448431/10^8 := by norm_num [stepTime]
  rw [← hD, storedTime400]
  unfold methodRate
  push_cast
  calc _ ≤ (1000001/10^8 * (6/400:ℝ)^2 * (5236/10000 * m)^4/12 +
        ((1000001/10^8)^2 * (6/400:ℝ)^2 * (5236/10000 * m)^6/12) * (448431/10^8) +
        ((1000001/10^8)^3 * (5236/10000 * m)^6/6) * (448431/10^8)^2) * (223 * (448431/10^8)) := by
          gcongr
    _ = (1000001/10^8 * (6/400:ℝ)^2 * (5236/10000)^4/12 * (223 * (448431/10^8))) * (m:ℝ)^4 +
        (((1000001/10^8)^2 * (6/400:ℝ)^2 * (5236/10000)^6/12 * (448431/10^8) +
        (1000001/10^8)^3 * (5236/10000)^6/6 * (448431/10^8)^2) * (223 * (448431/10^8))) *
          (m:ℝ)^6 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- **The Phase 2 program on any finite sum of waves.** -/
theorem run400 (u : Array Float) (hs : u.size = 400) (hf : AllFinite 400 u) (s : Finset Nat)
    (a : Nat → ℝ) (eps0 A : ℝ)
    (hinit : ∀ i : Fin 400,
      |val u i - waveSolution s a (1/100) 6 (cell (6/(400 : Nat)) i) 0| ≤ eps0)
    (hA : ∀ i : Fin 400, |val u i| ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (_root_.solve u).size = 400 ∧ AllFinite 400 (_root_.solve u) ∧ ∀ i : Fin 400,
      |val (_root_.solve u) i - waveSolution s a (1/100) 6 (cell (6/(400 : Nat)) i) 1| ≤
        eps0 + ∑ m ∈ s, |a m| * (14094/10^12 * (m:ℝ)^4 + 7/10^13 * (m:ℝ)^6) +
          ∑ m ∈ s, |a m| * ((m:ℝ)^2/10^18) + 13 * 223 * A / 2^53 := by
  obtain ⟨hsz, hfin, herr⟩ := waves_error (n := 400) (fun _ => _root_.dt) 223 (by norm_num)
    params400 (fun _ _ => step400) u hs hf (by norm_num) (1/100) 6 1 (by norm_num) (by norm_num)
    s a eps0 stepTime A (by norm_num [stepTime]) (fun _ _ => FluxWitnessP2.dt_ok.2.le)
    hinit hA hA0 hA1
  rw [solve_eq_run, FluxWitnessP2.steps_eq]
  refine ⟨hsz, hfin, fun i => (herr i).trans ?_⟩
  have h1 := Finset.sum_le_sum fun m (_ : m ∈ s) =>
    mul_le_mul_of_nonneg_left (method400_wave m) (abs_nonneg (a m))
  have h2 := Finset.sum_le_sum fun m (_ : m ∈ s) =>
    mul_le_mul_of_nonneg_left (show (waveK 6 m)^2 *
      |effD 0.01 (_root_.dx * _root_.dx) (6/(400 : Nat)) * storedTime (fun _ => _root_.dt) 223 -
        1/100 * 1| ≤ (m:ℝ)^2/10^18 by
      have hk : (waveK 6 m)^2 ≤ (m:ℝ)^2 := by
        have h6 : Real.pi / 6 ≤ 1 := by linarith [Real.pi_le_four]
        have h7 : waveK 6 m = m * (Real.pi / 6) := by unfold waveK; ring
        rw [h7, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (by positivity) h6)
      have h := mul_le_mul hk drift400 (abs_nonneg _) (sq_nonneg _)
      exact h.trans (le_of_eq (by ring))) (abs_nonneg (a m))
  push_cast at h1 h2 ⊢
  linarith

/-- The Phase 2 exact solution is the sum of a constant and wave 1. -/
theorem exactSolution_waves (x t : ℝ) :
    waveSolution (Finset.range 2) (fun m => if m = 0 then 1 else 1/2) (1/100) 6 x t =
      exactSolution x t := by
  simp [waveSolution, exactSolution, Finset.sum_range_succ, waveK, profile]
  ring

/-- **The Phase 2 theorem from the general one**, directly against the intended values. -/
theorem stored_run_from_waves :
    (_root_.solve startValues).size = 400 ∧ AllFinite 400 (_root_.solve startValues) ∧
      ∀ i : Fin 400, |val (_root_.solve startValues) i -
        exactSolution (((i.val : ℝ) + 1/2) * (6/400)) 1| ≤ 705 / 100000000000 := by
  have hstart (i : Fin 400) := FluxWitnessP2.startValues_cosine i
  have hinit (i : Fin 400) : |val startValues i -
      waveSolution (Finset.range 2) (fun m => if m = 0 then 1 else 1/2) (1/100) 6
        (cell (6/(400 : Nat)) i) 0| ≤ 1/10^15 := by
    have h := hstart i
    unfold initialBudgetWide at h
    rw [exactSolution_waves, FluxWitnessP2.exactSolution_initial]
    have e : Real.pi / 6 * cell (6/(400 : Nat)) i = Real.pi * (2 * (i.val:ℝ) + 1) / 800 := by
      unfold cell
      push_cast
      ring
    rw [e]
    exact h.trans (by norm_num)
  have hA (i : Fin 400) : |val startValues i| ≤ 2 := by
    have h := abs_le.mp (hstart i)
    unfold initialBudgetWide at h
    obtain ⟨c1, c2⟩ := abs_le.mp (Real.abs_cos_le_one (Real.pi * (2 * (i.val:ℝ) + 1) / 800))
    change |FloatLib.Floats.Formats.BinaryInterchange.Model.toReal _| ≤ 2
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  obtain ⟨hsz, hfin, herr⟩ := run400 startValues FluxWitnessP2.startValues_size
    FluxWitnessP2.startValues_finite (Finset.range 2) (fun m => if m = 0 then 1 else 1/2)
    (1/10^15) 2 hinit hA (by norm_num) (by norm_num)
  refine ⟨hsz, hfin, fun i => ?_⟩
  have h := herr i
  rw [exactSolution_waves] at h
  have e : cell (6/(400 : Nat)) i = ((i.val : ℝ) + 1/2) * (6/400) := by
    unfold cell
    push_cast
    ring
  rw [e] at h
  refine h.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end FluxWitnessP3
