import Lake
open Lake DSL
package fluxwitness_phase7 where
  -- share the downloaded packages with RC2 and the earlier phases
  packagesDir := "../rc2/lean/.lake/packages"
-- The earlier phases are used as they are, by path.
require fluxwitness_phase6 from "../phase6"
lean_exe runequations where
  root := `RunEquations
@[default_target] lean_lib FluxWitnessPhase7 where
  roots := #[`Formula, `ReadFormula, `NearCore, `Taylor, `EquationSolvers, `LineEquation,
    `Examples, `PlaneHeat, `Burgers, `Phase7Audit]
