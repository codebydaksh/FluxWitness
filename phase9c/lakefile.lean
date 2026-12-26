import Lake
open Lake DSL
package fluxwitness_phase9c where
  -- share the downloaded packages with RC2 and the earlier phases
  packagesDir := "../rc2/lean/.lake/packages"
-- The earlier phases are used as they are, by path.
require fluxwitness_phase9b from "../phase9b"
@[default_target] lean_lib FluxWitnessPhase9c where
  roots := #[`Transform, `TimeSum, `Square, `Cone, `Saddle, `Weights, `Negative, `Classification, `AztecDiamond, `RunSize, `Phase9cAudit]
