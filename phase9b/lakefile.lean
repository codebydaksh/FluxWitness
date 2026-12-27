import Lake
open Lake DSL
package fluxwitness_phase9b where
  -- share the downloaded packages with RC2 and the earlier phases
  packagesDir := "../rc2/lean/.lake/packages"
-- The earlier phases are used as they are, by path.
require fluxwitness_phase9 from "../phase9"
lean_exe runmembrane where
  root := `RunMembrane
@[default_target] lean_lib FluxWitnessPhase9b where
  roots := #[`TwoAngles, `Leapfrog, `PlaneKernel, `FrontValues, `Dimension, `LateCritical, `MembraneSolver, `MembraneError, `MembraneRun, `StandingWave, `SharpString,
    `EarlierWork, `Phase9bAudit]
