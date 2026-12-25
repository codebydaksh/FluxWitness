#!/usr/bin/env bash
# Runs the Lean solver and the C program and compares all 400 output cells bit for bit.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
gcc -std=c11 -O2 -ffp-contract=off -DIC_COSINE -o "$tmp/heat" "$here/../rc2/c/heat_1d_v2.c" -lm
"$tmp/heat" > "$tmp/c.csv"
python3 - "$tmp/c.csv" > "$tmp/c.bits" <<'PY'
import struct, sys
for line in open(sys.argv[1]).read().split()[1:]:
    print(struct.unpack("<Q", struct.pack("<d", float(line.split(",")[1])))[0])
PY
(cd "$here" && lake exe heatsolver) > "$tmp/lean.bits"
test "$(wc -l < "$tmp/lean.bits")" -eq 400
cmp "$tmp/c.bits" "$tmp/lean.bits"
echo "All 400 cells agree bit for bit."
