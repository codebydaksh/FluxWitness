import Lake
open Lake DSL
package fluxwitness_phase6 where
  -- share the downloaded packages with RC2 and the earlier phases
  packagesDir := "../rc2/lean/.lake/packages"
-- The earlier phases are used as they are, by path.
require fluxwitness_phase5 from "../phase5"
lean_exe runtransport where
  root := `RunTransport
@[default_target] lean_lib FluxWitnessPhase6 where
  roots := #[`ErrorCore, `HeatFromCore, `TransportSolver, `TransportRounding, `TransportExact,
    `TransportError, `Phase6Audit]
