import Lake
open Lake DSL
package fluxwitness_phase10 where
  -- share the downloaded packages with RC2 and the earlier phases
  packagesDir := "../rc2/lean/.lake/packages"
-- The earlier phases are used as they are, by path.
require fluxwitness_phase9c from "../phase9c"
@[default_target] lean_lib FluxWitnessPhase10 where
  roots := #[`GaussPair, `Corner, `SlowWaves, `CornerSum, `EveryLate, `Phase10Audit]
