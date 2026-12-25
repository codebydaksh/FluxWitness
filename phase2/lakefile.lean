import Lake
open Lake DSL
package fluxwitness_phase2 where
  -- share the downloaded packages with RC2 instead of fetching Mathlib twice
  packagesDir := "../rc2/lean/.lake/packages"
-- The frozen RC2 proofs are used as they are, by path.
require floatlib_workspace from "../rc2/lean"
@[default_target] lean_lib FluxWitnessPhase2 where
  roots := #[`HeatSolver, `FloatBridge, `StepAgreement, `StartingValues,
    `ExactSolution, `SolverRun, `Phase2Audit]
/- The post-RC2 supplement with the nominal-reference theorem, also used as it is. -/
lean_lib NominalReference where
  srcDir := "../supplements/nominal-reference/lean"
  roots := #[`WiderInitial, `NominalHeatParameters, `NominalHeatProfile, `NominalHeatBenchmark]
lean_exe heatsolver where
  root := `HeatSolver
