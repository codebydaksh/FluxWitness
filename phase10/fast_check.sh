#!/usr/bin/env bash
# The short test of this folder. It downloads only the Mathlib files that are needed, builds only this folder and what it uses, and checks the result three
# ways: the axiom lists, leanchecker (Lean's own kernel) and nanoda (a separate kernel). Needs about 7 GB of memory.
# It does not replace the full test in .github/workflows/clean-build.yml, which builds everything.   Usage:   bash phase10/fast_check.sh
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
export MATHLIB_NO_CACHE_ON_UPDATE=1
step() { echo; echo "== $1  ($(date -u +%H:%M:%S))"; }

step "packages, and the needed part of Mathlib"
cd "$root/rc2/lean"
lake build cache                     # fetches the pinned packages and builds the download tool
python3 "$root/checks/needed_mathlib.py" EveryLate Phase10Audit > "$tmp/modules"
xargs lake exe cache get < "$tmp/modules" 2>&1 | tr '\r' '\n' | tail -2

step "build"
cd "$root/phase10"
lake build
lake env lean Phase10Audit.lean > "$tmp/audit.log" 2>&1 || { cat "$tmp/audit.log"; exit 1; }
cat "$tmp/audit.log"
python3 "$root/checks/axioms.py" --self-test
python3 "$root/checks/axioms.py" Phase10Audit.lean "$tmp/audit.log"

step "leanchecker"
for m in GaussPair Corner SlowWaves CornerSum EveryLate; do lake env leanchecker "$m"; echo "ok  phase10/$m"; done

step "nanoda"
ulimit -s unlimited || true
names="$(sed -n 's/^nanoda \(FluxWitnessP10\.\)/\1/p' "$root/checks/required.txt")"
lake env leanexport EveryLate -- $names > "$tmp/export.ndjson"     # one export with all of them, since they share almost everything
cat > "$tmp/config.json" <<J
{"export_file_path":"$tmp/export.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"pp_declars":["$(echo $names | sed 's/ /","/g')"],"pp_to_stdout":true,"print_success_message":true}
J
echo "$names"
echo "export sha256 $(sha256sum "$tmp/export.ndjson" | cut -d' ' -f1)"
lake env nanoda_bin "$tmp/config.json" > "$tmp/nanoda.log"
for name in $names; do grep -q "$name" "$tmp/nanoda.log" || { echo "nanoda did not print $name" >&2; exit 1; }; done
grep Checked "$tmp/nanoda.log"

step "exact test"
python3 "$root/phase10/check_every_late.py"
echo; echo "All checks of phase10 passed."
