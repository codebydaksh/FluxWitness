"""The certified run of `stored_membrane_run`, measured at every step from 0 to 1000 from the very numbers in the proof file.
The errors are computed from a Python copy of the program. The compiled Lean program is run at the steps in `lean_steps`, and must give the same bits.
Phase 9b measured the same wave from starting values rounded in another way; both runs are shown here. Python standard library only.
Usage, from phase9c/, after `lake build runmembrane` in phase9b/:   python measure_certified.py"""
import re, sys
from fractions import Fraction as F
from pathlib import Path
here = Path(__file__).parent; p9b = here.parent / "phase9b"
sys.path.insert(0, str(here.parent / "phase4"))
from measure_series import PI, bits, cos, fix, real
import math, subprocess
end = ".exe" if sys.platform == "win32" else ""
exe = p9b / ".lake" / "build" / "bin" / ("runmembrane" + end)
text = (p9b / "MembraneRun.lean").read_text(encoding="utf8")
block = text[text.index("def waveBits"):]; block = block[block.index("#[") + 2:]; block = block[:block.index("]")]
certified = [int(t, 0) for t in re.findall(r"0x[0-9a-fA-F]+|\d+", block)]
def need(ok, text):
    if not ok: raise SystemExit("FAILED: " + text)
need(len(certified) == 1024, "1024 starting values")
lean_steps = sorted({*range(0, 1001, 50), 1, 2, 931, 976, 999})
def lean_run(k, start):
    lines = "\n".join(map(str, [32, 32, k, bits(0.5), bits(0.5)] + [0] * 1024 + start)) + "\n"
    return [int(t) for t in subprocess.run([str(exe)], input=lines, capture_output=True, text=True, check=True).stdout.split()]
wave = [cos(PI * (2 * i + 1) / 32) for i in range(32)]
exact0 = [x * y for x in wave for y in wave]
rounded = [bits(float(x)) for x in exact0]
print("starting values that differ between the proof file and the Phase 9b measurement:", sum(p != q for p, q in zip(certified, rounded)), "of 1024")
root2 = F(math.isqrt(2 * 10**120), 10**60)
def levels(start):
    """The program, step by step, in ordinary binary64 arithmetic with the same order of operations."""
    n = 32; at = lambda u, i, j: u[(i % n) * n + j % n]
    ring = lambda u, i, j: 0.5 * (at(u, i - 1, j) + at(u, i + 1, j)) + 0.5 * (at(u, i, j - 1) + at(u, i, j + 1))
    u = [real(b) for b in start]; u = [float(x) for x in u]
    v = [0.5 * ring(u, i, j) + 0.0 for i in range(n) for j in range(n)]
    while True:
        yield u
        u, v = v, [ring(v, i, j) - u[i * n + j] for i in range(n) for j in range(n)]
# cos(2 sqrt2 pi t) at t = k / (32 sqrt2) is cos(pi k / 16): the exact wave has period 32 steps
clock = [cos(fix(PI * k / 16)) for k in range(32)]
for name, start in (("numbers in the proof file", certified), ("Phase 9b measurement", rounded)):
    worst, where = F(0), 0
    for k, u in zip(range(1001), levels(start)):
        err = max(abs(F(x) - clock[k % 32] * e) for x, e in zip(u, exact0))
        if err > worst: worst, where = err, k
        if k in lean_steps: need(lean_run(k, start) == [bits(x) for x in u], f"Python and Lean differ at step {k}")
    need(worst <= F(21, 10**10), "the proved bound")
    print(f"{name:<28} largest error over steps 0 to 1000: {float(worst):.3e} (at step {where}); at step 1000: {float(err):.3e}")
print("proved for every one of these steps: 2.100e-09. ")
print(f"The compiled Lean program gave the same 1024 bit patterns at all {len(lean_steps)} steps where it was run, 931, 976 and 1000 among them.")
print("The scheme itself is exact for this wave, so this shows rounding only. Phase 9b measures waves with a method error.")
