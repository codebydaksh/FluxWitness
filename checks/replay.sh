#!/usr/bin/env bash
# Independent checks of the main theorems. All tools come with the Lean 4.35.0 toolchain.
#   leanchecker  replays every proof module with Lean's kernel
#   leanexport   writes a theorem and everything it depends on to a text file
#   nanoda_bin   checks that file with a separate kernel written in Rust, and allows only the three standard axioms
# Needs about 7 GB of memory. Usage, after `lake exe cache get` in rc2/lean:   bash checks/replay.sh
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
ulimit -s unlimited || true
for dir in phase2 phase3 phase4 phase5 phase6 phase7 phase8 phase9 phase9b phase9c phase10; do (cd "$root/$dir" && lake build | tail -1); done
cd "$root/phase7"
echo "lean:   $(lean --version)"
echo "nanoda: $(lake env nanoda_bin --help | head -1)"
echo
echo "== leanchecker"
for dir in phase2 phase3 phase4 phase5 phase6 phase7 phase8 phase9 phase9b phase9c phase10; do
  for file in "$root/$dir"/*.lean; do
    m="$(basename "$file" .lean)"
    case "$m" in lakefile|RunGiven|RunTransport|RunEquations|RunWave|RunMembrane|*Audit) continue ;; esac
    # an explicit test: with `&&` alone, bash would go on after a failed module
    if ! (cd "$root/$dir" && lake env leanchecker "$m"); then echo "FAILED $dir/$m" >&2; exit 1; fi
    echo "ok  $dir/$m"
  done
done
echo
echo "== nanoda"
seen=""
check() {  # module theorem
  lake env leanexport "$1" -- "$2" > "$tmp/export.ndjson"
  cat > "$tmp/config.json" <<J
{"export_file_path":"$tmp/export.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"pp_declars":["$2"],"pp_to_stdout":true,"print_success_message":true}
J
  case " $seen " in *" $2 "*) echo "listed twice: $2" >&2; exit 1 ;; esac
  seen="$seen $2"
  echo "$2"
  echo "  export sha256 $(sha256sum "$tmp/export.ndjson" | cut -d' ' -f1)"
  lake env nanoda_bin "$tmp/config.json" | grep Checked | sed 's/^/  /'
}
check SolverRun     FluxWitnessP2.stored_run_error
check SeriesRun     FluxWitnessP4.series_run_error
check SmoothProfile FluxWitnessP4.smooth_error
check SchemeRate    FluxWitnessP5.scheme_converges
check ProgramRate   FluxWitnessP5.program_second_order
check ProgramRate   FluxWitnessP5.program_smooth
check HeatFromCore  FluxWitnessP6.heat_rounding_again
check TransportError FluxWitnessP6.transport_error
check TransportExact FluxWitnessP6.moved_unique
check Formula       FluxWitnessP7.rounding_bound
check LineEquation  FluxWitnessP7.line_error
check PlaneHeat     FluxWitnessP7.plane_error
check Burgers       FluxWitnessP7.burgers_error
cd "$root/phase8"
check HeatUnique    FluxWitnessP8.heat_unique
check HeatUnique    FluxWitnessP8.heat_exists
check FixedTime     FluxWitnessP8.scheme_fixed_time
check FixedTime     FluxWitnessP8.program_fixed_time
check BenchmarkUnique FluxWitnessP8.stored_run_any
check BenchmarkUnique FluxWitnessP8.series_run_any
cd "$root/phase9"
check WaveKernel    FluxWitnessP9.fundamental_nonneg
check WaveKernel    FluxWitnessP9.wave_stable
check WaveExact     FluxWitnessP9.wave_unique
check WaveError     FluxWitnessP9.wave_error
check SquareSum     FluxWitnessP9.cheb_weights
check StringGrid    FluxWitnessP9.string_stable
check WaveExact     FluxWitnessP9.wave_exists
check StringExample FluxWitnessP9.sine_string
cd "$root/phase9b"
check PlaneKernel   FluxWitnessP9b.planePush_square
check PlaneKernel   FluxWitnessP9b.planePush_nonneg
check MembraneRun   FluxWitnessP9b.stored_membrane_run
check FrontValues   FluxWitnessP9b.planePush_layers
check FrontValues   FluxWitnessP9b.planePush_negative_near
check FrontValues   FluxWitnessP9b.planePush_negative_ratio
check PlaneKernel   FluxWitnessP9b.spacePush_negative
check Dimension     FluxWitnessP9b.gridPush_negative
check Dimension     FluxWitnessP9b.gridPush_two
check Leapfrog      FluxWitnessP9b.leapfrog_error
check MembraneError FluxWitnessP9b.membrane_error
check StandingWave  FluxWitnessP9b.standing_wave
check SharpString   FluxWitnessP9b.wave_error_sharp
check EarlierWork   FluxWitnessP9b.boldo_lemma_two
check EarlierWork   FluxWitnessP9b.line_from_plane
cd "$root/phase9c"
check Negative       FluxWitnessP9c.negative_infinitely_often
check Classification FluxWitnessP9c.nonneg_iff
check Classification FluxWitnessP9c.eventually_nonneg_iff
check Classification FluxWitnessP9c.plane_iff
check AztecDiamond   FluxWitnessP9c.creation_rate
check RunSize        FluxWitnessP9c.run_size
cd "$root/phase10"
check EveryLate FluxWitnessP10.negative_every_late
check EveryLate FluxWitnessP10.bad_every_late
check EveryLate FluxWitnessP10.often_nonneg_iff
check EveryLate FluxWitnessP10.plane_every_late
# every theorem that required.txt asks for must have been checked above
for name in $(sed -n 's/^nanoda //p' "$root/checks/required.txt"); do
  case " $seen " in *" $name "*) ;; *) echo "required but not checked: $name" >&2; exit 1 ;; esac
done
echo
echo "nanoda: $(echo $seen | wc -w) theorems checked, none of the required ones missing. All checks passed."
