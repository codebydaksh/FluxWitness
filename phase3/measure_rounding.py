"""Measured rounding error of the Lean solver against the proved bound 13 K A / 2^53.

Runs the compiled solver, then repeats the same scheme in 300-bit fixed-point arithmetic from the
same stored numbers. Also checks the conditions of the theorem on every run. Python standard library only.
Usage, from phase3/:   lake build rungrid   then   python measure_rounding.py
"""
import struct, subprocess, sys
from fractions import Fraction as F
from pathlib import Path

exe = Path(__file__).parent / ".lake" / "build" / "bin" / ("rungrid.exe" if sys.platform == "win32" else "rungrid")
bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
real = lambda b: F(struct.unpack("<d", struct.pack("<Q", b))[0])
S = 1 << 300

def measure(n, K, seed, d, width, size):
    out = subprocess.run([str(exe), str(n), str(K), str(seed), str(bits(d)), str(bits(width)), str(bits(size))],
                         capture_output=True, text=True, check=True).stdout.split()
    v = [real(int(x)) for x in out]
    assert len(v) == 1 + n + K + n
    q, u, ts, got = v[0], v[1:1+n], v[1+n:1+n+K], v[1+n+K:]
    A = max(map(abs, u))
    assert all(t >= 0 and 2 * F(d) * t <= q for t in ts) and F(1, 2**200) <= q <= 2**200
    x = [int(c * S) for c in u]
    def euler(w, lam):
        return [w[i] + (lam * (w[min(i+1, n-1)] - 2*w[i] + w[max(i-1, 0)]) >> 300) for i in range(n)]
    for t in ts:
        lam = int(F(d) * t / q * S)
        y = euler(euler(x, lam), lam)
        x = [(a + b) >> 1 for a, b in zip(x, y)]
    err = max(abs(g - F(c, S)) for g, c in zip(got, x))
    bound = 13 * K * A / 2**53
    assert err <= bound, "bound violated"
    return float(err), float(bound)

print(f"{'cells':>6} {'steps':>6} {'diffusivity':>12} {'width':>8} {'size':>8} {'measured':>11} {'proved':>11} {'factor':>7}")
cases = [(1, 50, 1, 0.01, 1.0, 1.0), (2, 50, 2, 0.01, 1.0, 1.0), (10, 100, 3, 0.01, 6.0, 1.0),
         (50, 1, 4, 0.3, 2.0, 1.0), (50, 500, 5, 0.3, 2.0, 1.0), (200, 300, 6, 1.7, 0.01, 1000.0),
         (400, 223, 7, 0.01, 6.0, 1.5), (800, 200, 8, 1e-6, 100.0, 1e-9), (2000, 60, 9, 25.0, 1e-3, 1e12)]
for c in cases:
    e, b = measure(*c)
    print(f"{c[0]:>6} {c[1]:>6} {c[3]:>12g} {c[4]:>8g} {c[5]:>8g} {e:>11.3e} {b:>11.3e} {b/e if e else float('inf'):>7.1f}")
worst = max((lambda r: r[0] / r[1])(measure(20, 1, s, 0.37, 1.3, 1.0)) for s in range(400))
print(f"One step, 400 random starts on 20 cells: worst measured / proved = {worst:.3f}")
