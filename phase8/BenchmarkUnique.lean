import FixedTime
import SolverRun
import SeriesRun

/-! The two stored 400-cell runs, against any classical solution. -/

set_option autoImplicit false

namespace FluxWitnessP8
open Set Filter Topology
open heat_reference FluxWitnessP2 heat_grid_bridge
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.FloatFormat

/-- The formula used in Phase 2 is a classical solution. -/
theorem exactSolution_solves (T : ℝ) :
    HeatSolution (1/100) 6 T (fun x => 1/2 * Real.cos (Real.pi / 6 * x) + 1) exactSolution := by
  have slope (x t : ℝ) : HasDerivAt (fun z => exactSolution z t)
      (1/2 * spatialDerivative (1/100) (Real.pi / 6) x t) x :=
    ((space_derivative (1/100) (Real.pi / 6) x t).const_mul (1/2)).add_const 1
  refine ⟨?_, fun x _ => exactSolution_initial x, ?_, ?_, ?_⟩
  · unfold exactSolution profile
    fun_prop
  · intro x _ t _
    refine ⟨_, _, Eventually.of_forall fun y => slope y t,
      (space_second_derivative (1/100) (Real.pi / 6) x t).const_mul (1/2), ?_⟩
    exact ((((time_derivative (1/100) (Real.pi / 6) x t).const_mul (1/2)).add_const 1).congr_deriv
      (by ring)).hasDerivWithinAt
  · intro t _
    have h := (slope 0 t).differentiableAt.hasDerivAt
    rw [(exactSolution_boundary t).1] at h
    exact h.hasDerivWithinAt
  · intro t _
    have h := (slope 6 t).differentiableAt.hasDerivAt
    rw [(exactSolution_boundary t).2] at h
    exact h.hasDerivWithinAt

/-- **The stored run, against any classical solution `u`.** No condition on the program is left. -/
theorem stored_run_any (u : ℝ → ℝ → ℝ)
    (hu : HeatSolution (1/100) 6 1 (fun x => 1/2 * Real.cos (Real.pi / 6 * x) + 1) u) :
    (_root_.solve startValues).size = 400 ∧ ∀ i : Fin 400,
      Model.isFinite (cells (_root_.solve startValues) i) = true ∧
        |Model.toReal (cells (_root_.solve startValues) i) -
          u (((i.val : ℝ) + 1/2) * (6/400)) 1| ≤ 705 / 100000000000 := by
  obtain ⟨h1, h2⟩ := stored_run_error
  refine ⟨h1, fun i => ⟨(h2 i).1, ?_⟩⟩
  have hi : (i.val : ℝ) + 1 ≤ 400 := by exact_mod_cast i.isLt
  have hi0 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  rw [heat_unique (1/100) 6 1 (by norm_num) (by norm_num) _ u exactSolution hu
    (exactSolution_solves 1) _ 1 ⟨by positivity, by linarith⟩ ⟨by norm_num, le_rfl⟩]
  exact (h2 i).2

/-- **The stored run with every wave (Phase 4), against any classical solution `u`** with the
starting profile `(4 - 2 cos θ) / (5 - 4 cos θ)`, `θ = π x / 6`. -/
theorem series_run_any (u : ℝ → ℝ → ℝ)
    (hu : HeatSolution (1/100) 6 1 (fun x => (4 - 2 * Real.cos (Real.pi / 6 * x)) /
      (5 - 4 * Real.cos (Real.pi / 6 * x))) u) :
    (_root_.solve FluxWitnessP4.seriesStart).size = 400 ∧
      FluxWitnessP3.AllFinite 400 (_root_.solve FluxWitnessP4.seriesStart) ∧
      ∀ i : Fin 400, |FluxWitnessP3.val (_root_.solve FluxWitnessP4.seriesStart) i -
        u (cell (6/(400 : Nat)) i) 1| ≤ 213 / 10^8 := by
  obtain ⟨h1, h2, h3⟩ := FluxWitnessP4.series_run_error
  refine ⟨h1, h2, fun i => ?_⟩
  have ha : Summable fun m : Nat => |((1/2 : ℝ))^m| := by
    simpa [abs_pow] using summable_geometric_two
  have sol := series_solves (1/100) 6 1 (by norm_num) (by norm_num) (fun m => (1/2)^m) ha
  have e : (fun x : ℝ => ∑' m : Nat, (1/2 : ℝ)^m * Real.cos (FluxWitnessP3.waveK 6 m * x)) =
      fun x => (4 - 2 * Real.cos (Real.pi / 6 * x)) / (5 - 4 * Real.cos (Real.pi / 6 * x)) := by
    funext x
    rw [← (FluxWitnessP4.series_closed (Real.pi / 6 * x)).tsum_eq]
    refine tsum_congr fun m => ?_
    unfold FluxWitnessP3.waveK
    rw [show (m:ℝ) * Real.pi / 6 * x = m * (Real.pi / 6 * x) by ring]
  rw [e] at sol
  rw [heat_unique (1/100) 6 1 (by norm_num) (by norm_num) _ u _ hu sol _ 1
    (FluxWitnessP5.cell_mem 6 (by norm_num) i) ⟨by norm_num, le_rfl⟩]
  exact h3 i

end FluxWitnessP8
