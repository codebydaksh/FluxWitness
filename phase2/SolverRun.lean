import StepAgreement
import StartingValues
import ExactSolution
import NominalHeatBenchmark

/-! The whole run: 223 steps of the Lean solver.

The error bound is about `solve`, the function that `main` in `HeatSolver.lean` runs. -/

set_option autoImplicit false

namespace FluxWitnessP2
open heat_rounding heat_1d.FiniteGrid FluxWitness400 FluxWitnessNominal
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.FloatFormat
open FluxWitnessR1 (asLib)

/-- The solver computes 223 steps. -/
theorem steps_eq : _root_.steps = 223 := by decide +kernel

theorem dt_bits : _root_.dt = Float.ofBits 4571820073743848177 := by decide +kernel

theorem dt_ok : Fin64 _root_.dt ∧ dec _root_.dt = stepTime := by
  rw [dt_bits]
  have h : Model.toDyadic? (asLib (Float.ofBits 4571820073743848177)) = some
      { negative := false, significand := 5170051590165233, exponent := -60 } := by rfl
  refine ⟨by unfold Fin64; rfl, ?_⟩
  unfold dec
  rw [Model.toReal_eq, h]
  norm_num [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.signedSignificand, stepTime]

/-- Every prefix of the run stays finite and equals the rounded evolution of RC2. -/
theorem run_eq_evolution (u : Array Float) (hs : u.size = 400)
    (hf : ∀ i, Model.isFinite (cells u i) = true)
    (hi : ∀ i, |Model.toReal (cells u i) -
      (1/2 * Real.cos (Real.pi * (2 * (i.val : ℝ) + 1) / 800) + 1)| ≤ initialBudgetWide)
    (k : Nat) (hk : k ≤ 223) :
    (Nat.repeat (_root_.heun _root_.dt (_root_.dx * _root_.dx)) k u).size = 400 ∧
      ∀ i, Model.isFinite
          (cells (Nat.repeat (_root_.heun _root_.dt (_root_.dx * _root_.dx)) k u) i) = true ∧
        Model.toReal (cells (Nat.repeat (_root_.heun _root_.dt (_root_.dx * _root_.dx)) k u) i) =
          roundedEvolution c1Arithmetic (fun _ => stepTime)
            (fun j => Model.toReal (cells u j)) k i := by
  let u0 : Fin 400 → ℝ := fun j => Model.toReal (cells u j)
  have initRange : Bounded (-(151/100)) (151/100) u0 := by
    intro i
    have h := abs_le.mp (hi i)
    unfold initialBudgetWide at h
    change -(151/100) ≤ Model.toReal (cells u i) ∧ Model.toReal (cells u i) ≤ 151/100
    constructor <;> linarith only [Real.neg_one_le_cos (Real.pi * (2 * (i.val : ℝ) + 1) / 800),
      Real.cos_le_one (Real.pi * (2 * (i.val : ℝ) + 1) / 800), h.1, h.2]
  have cap : |stepTime| ≤ 9/2000 := by norm_num [stepTime]
  have range (j : Nat) (hj : j ≤ 223) :
      Bounded (-2) 2 (roundedEvolution c1Arithmetic (fun _ => stepTime) u0 j) :=
    (roundedEvolution_error_and_range c1Arithmetic rfl rfl spacing (151/100)
      (by norm_num [spacing]) (fun _ => stepTime) u0 223
      (fun _ => by norm_num [stepTime]) (fun _ => cap)
      (fun _ => by norm_num [effectiveDiffusivity, storedD, spacing, storedQ, stepTime])
      initRange (by norm_num [roundingDelta]) j hj).2
  induction k with
  | zero => exact ⟨hs, fun i => ⟨hf i, rfl⟩⟩
  | succ k ih =>
    obtain ⟨hsz, hcells⟩ := ih (by omega)
    set v := Nat.repeat (_root_.heun _root_.dt (_root_.dx * _root_.dx)) k u with hv
    have hstep : Nat.repeat (_root_.heun _root_.dt (_root_.dx * _root_.dx)) (k+1) u =
        _root_.heun _root_.dt (_root_.dx * _root_.dx) v := rfl
    rw [hstep]
    have hvf : ∀ i, Model.isFinite (cells v i) = true := fun i => (hcells i).1
    have hgrid : (fun j => Model.toReal (cells v j)) =
        roundedEvolution c1Arithmetic (fun _ => stepTime) u0 k := funext fun i => (hcells i).2
    have hvb : ∀ i, |Model.toReal (cells v i)| ≤ 2 := by
      intro i
      rw [(hcells i).2]
      exact abs_le.mpr (range k (by omega) i)
    refine ⟨(heun_size _ _ _).trans hsz, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := heun_eq_interpretedStep v _root_.dt hsz hvf hvb dt_ok.1
      (by rw [dt_ok.2]; exact cap) i
    refine ⟨h1, ?_⟩
    rw [h2, dt_ok.2, FluxWitnessC2.decoded_step_agrees (cells v) stepTime hvf hvb cap i, hgrid]
    rfl

/-- **Error of the Lean solver at time 1.** For any 400 finite starting values within `10⁻¹⁵` of
the cosine profile, `solve` returns 400 finite values, each within `7.05 × 10⁻⁹` of the exact
solution of the heat problem at time 1 and the centre of the cell. -/
theorem solve_error (u : Array Float) (hs : u.size = 400)
    (hf : ∀ i, Model.isFinite (cells u i) = true)
    (hi : ∀ i, |Model.toReal (cells u i) -
      (1/2 * Real.cos (Real.pi * (2 * (i.val : ℝ) + 1) / 800) + 1)| ≤ initialBudgetWide) :
    (_root_.solve u).size = 400 ∧ ∀ i,
      Model.isFinite (cells (_root_.solve u) i) = true ∧
        |Model.toReal (cells (_root_.solve u) i) -
          exactSolution (((i.val : ℝ) + 1/2) * (6/400)) 1| ≤ 705 / 100000000000 := by
  obtain ⟨hsz, h⟩ := run_eq_evolution u hs hf hi 223 le_rfl
  unfold _root_.solve
  rw [steps_eq]
  refine ⟨hsz, fun i => ⟨(h i).1, ?_⟩⟩
  rw [(h i).2, ← nominalCell_eq]
  exact nominal_benchmark (fun j => Model.toReal (cells u j)) hi i

/-- **The fixed run, with no hypotheses.** Running `solve` on the 400 stored starting values gives
400 finite numbers within `7.05 × 10⁻⁹` of the exact solution at time 1. -/
theorem stored_run_error :
    (_root_.solve startValues).size = 400 ∧ ∀ i,
      Model.isFinite (cells (_root_.solve startValues) i) = true ∧
        |Model.toReal (cells (_root_.solve startValues) i) -
          exactSolution (((i.val : ℝ) + 1/2) * (6/400)) 1| ≤ 705 / 100000000000 :=
  solve_error startValues startValues_size startValues_finite startValues_cosine

/-- `startValues` is what `main` passes to `solve`. -/
theorem startValues_is_main_input : startValues = _root_.start.map Float.ofBits := rfl

end FluxWitnessP2
