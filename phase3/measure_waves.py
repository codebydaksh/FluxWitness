"""Measured total error of the Lean solver on sums of cosine waves, against the bound of `waves_error`.

The exact solution is computed in 200-bit arithmetic. Python standard library only.
Usage, from phase3/:   lake build rungiven   then   python measure_waves.py
"""
import math, random, re, struct, subprocess, sys
from fractions import Fraction as F
from pathlib import Path

here = Path(__file__).parent
exe = here / ".lake" / "build" / "bin" / ("rungiven.exe" if sys.platform == "win32" else "rungiven")
bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
real = lambda b: F(struct.unpack("<d", struct.pack("<Q", b))[0])
P = 200
fix = lambda x: F(round(x * 2**P), 2**P)

def arctan_inv(k):
    s, t, i = F(0), F(1, k), 0
    while t > F(1, 2**(P + 20)):
        s += F((-1)**i, 2*i + 1) * t
        t = t / k**2
        i += 1
    return s
PI = fix(4 * (4 * arctan_inv(5) - arctan_inv(239)))

def series(x, start, step, sign):
    s, t, i = F(0), F(1), start
    while abs(t) > F(1, 2**(P + 5)):
        s += t
        for _ in range(step):
            i += 1
            t = t * x / i
        t = fix(sign * t)
    return s
cos = lambda x: series(fix(x), 0, 2, -1)
def _exp(x):
    y = series(fix(x / 1024), 0, 1, 1)
    for _ in range(10):
        y = fix(y * y)
    return y

def rate(D, h, k, cap):
    return D*h**2*k**4/12 + D**2*h**2*k**6/12*cap + D**3*k**6/6*cap**2

def measure(n, a, d, L, T, start=None):
    """a: list of (wave number, coefficient)"""
    dx = L / n; q = dx * dx
    K = math.ceil(T / (0.4 * q / (2.0 * d)))
    dt = T / K
    if start is None:
        start = [bits(sum(c * math.cos(m * math.pi * (i + 0.5) / n) for m, c in a)) for i in range(n)]
    text = "\n".join(map(str, [n, K, bits(d), bits(q)] + [bits(dt)] * K + start)) + "\n"
    out = [real(int(x)) for x in subprocess.run([str(exe)], input=text, capture_output=True, text=True, check=True).stdout.split()]
    assert len(out) == n
    u = [real(b) for b in start]
    fd, fq, ft, FL, FT = F(d), F(q), F(dt), F(L), F(T)
    D = F(str(d))                                   # intended diffusivity, as written in decimal
    assert 2 * fd * ft <= fq
    h = FL / n
    k = {m: m * PI / FL for m, _ in a}
    decay = {m: _exp(-fix(D * k[m]**2 * FT)) for m, _ in a}
    start_err = end_err = F(0)
    for i in range(n):
        c = {m: cos(m * PI * (2*i + 1) / (2*n)) for m, _ in a}
        start_err = max(start_err, abs(u[i] - sum(F(x) * c[m] for m, x in a)))
        end_err = max(end_err, abs(out[i] - sum(F(x) * decay[m] * c[m] for m, x in a)))
    effD = fd * h * h / fq
    A = max(map(abs, u))
    method = sum(abs(F(x)) * rate(effD, h, k[m], ft) * K * ft for m, x in a)
    drift = sum(abs(F(x)) * k[m]**2 * abs(effD * K * ft - D * FT) for m, x in a)
    rounding = 13 * K * A / 2**53
    bound = start_err + method + drift + rounding
    assert end_err <= bound, "bound violated"
    return K, float(end_err), float(bound), float(method), float(rounding)

print(f"{'run':<26} {'cells':>5} {'steps':>5} {'measured':>10} {'proved':>10} {'method':>10} {'rounding':>10}")
def show(name, n, a, d, L, T, start=None):
    K, e, b, m, r = measure(n, a, d, L, T, start)
    print(f"{name:<26} {n:>5} {K:>5} {e:>10.3e} {b:>10.3e} {m:>10.3e} {r:>10.3e}")
text = (here / "FourTermRun.lean").read_text(encoding="utf8")
stored = [int(x) for x in re.search(r"fourTermBits : Array UInt64 := #\[(.*?)\]", text, re.S).group(1).split(",")]
assert len(stored) == 400
show("four terms, stored", 400, [(m, 0.5**m) for m in range(4)], 0.01, 6.0, 1.0, stored)
show("constant and wave 1", 400, [(0, 1.0), (1, 0.5)], 0.01, 6.0, 1.0)
rnd = random.Random(1)
for n, waves, d, L, T in [(50, 3, 0.3, 2.0, 0.05), (100, 10, 0.01, 1.0, 0.5), (200, 20, 0.01, 6.0, 1.0), (300, 5, 1.7, 0.5, 0.002)]:
    a = [(m, rnd.uniform(-1, 1)) for m in rnd.sample(range(0, 2 * waves), waves)]
    show(f"{waves} random waves", n, a, d, L, T)
