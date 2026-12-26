"""Measured total error of the Lean solver against the bound of `series_error` (Phase 4).

The bound uses the exact factor of each wave. The Phase 3 bound is printed next to it.
Everything except the solver run is computed in 200-bit arithmetic. Python standard library only.
Usage, from phase4/:   lake build @fluxwitness_phase3/rungiven   then   python measure_series.py
"""
import math, random, re, struct, subprocess, sys
from fractions import Fraction as F
from pathlib import Path

here = Path(__file__).parent
exe = here.parent / "phase3" / ".lake" / "build" / "bin" / ("rungiven.exe" if sys.platform == "win32" else "rungiven")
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

def cos(x):
    x = x % (2 * PI)
    x2, s, t, i = fix(x * x), F(0), F(1), 0
    while abs(t) > F(1, 2**(P + 5)):
        s += t
        i += 2
        t = fix(-t * x2 / (i * (i - 1)))
    return s

def exp(x):
    x = fix(x)
    if x < -400:
        return F(0)
    y, s, t, i = fix(x / 1024), F(0), F(1), 0
    while abs(t) > F(1, 2**(P + 5)):
        s += t
        i += 1
        t = fix(t * y / i)
    for _ in range(10):
        s = fix(s * s)
    return s

def measure(n, a, d, L, T, start=None, tail=0):
    """a: list of (wave number, coefficient). tail: bound for the sum of |a_m| over all waves left out of a."""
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
    k = {m: fix(m * PI / FL) for m, _ in a}
    heat = {m: exp(-D * k[m]**2 * FT) for m, _ in a}
    def scheme(m):
        z = 2 * fd * ft / fq * (1 - cos(m * PI / n))   # 4 r sin² θ with θ = m π / (2n)
        g, r, e = fix(1 - z + z * z / 2), F(1), K
        while e:                                       # g^K
            if e & 1: r = fix(r * g)
            g = fix(g * g); e >>= 1
        return r
    ctab = [cos(PI * j / (2 * n)) for j in range(4 * n)]
    start_err = end_err = F(0)
    for i in range(n):
        c = {m: ctab[m * (2*i + 1) % (4 * n)] for m, _ in a}
        start_err = max(start_err, abs(u[i] - sum(F(x) * c[m] for m, x in a)))
        end_err = max(end_err, abs(out[i] - sum(F(x) * heat[m] * c[m] for m, x in a)))
    start_err, end_err = start_err + tail, end_err + tail
    A = max(map(abs, u))
    rounding = 13 * K * A / 2**53
    new = start_err + sum(abs(F(x)) * abs(scheme(m) - heat[m]) for m, x in a) + tail + rounding
    effD, h = fd * (FL/n)**2 / fq, FL / n
    rate = lambda k: effD*h**2*k**4/12 + effD**2*h**2*k**6/12*ft + effD**3*k**6/6*ft**2
    old = start_err + sum(abs(F(x)) * (rate(k[m]) * K * ft + k[m]**2 * abs(effD*K*ft - D*FT)) for m, x in a) + rounding
    assert end_err <= new, "bound violated"
    return K, float(end_err), float(new), float(old)

def main():
    print(f"{'run':<28} {'cells':>5} {'steps':>5} {'measured':>10} {'Phase 4':>10} {'Phase 3':>10}  measured/Phase 4")
    def show(name, n, a, d, L, T, start=None, tail=0):
        K, e, b, old = measure(n, a, d, L, T, start, tail)
        print(f"{name:<28} {n:>5} {K:>5} {e:>10.3e} {b:>10.3e} {old:>10.3e}  {100*e/b:.0f}%", flush=True)
    def stored(path, name):
        text = path.read_text(encoding="utf8")
        v = [int(x) for x in re.search(name + r" : Array UInt64 := #\[(.*?)\]", text, re.S).group(1).split(",")]
        assert len(v) == 400
        return v
    show("infinite series, stored", 400, [(m, 0.5**m) for m in range(150)], 0.01, 6.0, 1.0, stored(here / "SeriesRun.lean", "seriesBits"), F(1, 2**149))
    show("four terms, stored", 400, [(m, 0.5**m) for m in range(4)], 0.01, 6.0, 1.0, stored(here.parent / "phase3" / "FourTermRun.lean", "fourTermBits"))
    show("constant and wave 1, stored", 400, [(0, 1.0), (1, 0.5)], 0.01, 6.0, 1.0, stored(here.parent / "phase2" / "HeatSolver.lean", "def start"))
    rnd = random.Random(1)
    for n, waves, d, L, T in [(50, 3, 0.3, 2.0, 0.05), (100, 10, 0.01, 1.0, 0.5), (200, 20, 0.01, 6.0, 1.0), (300, 5, 1.7, 0.5, 0.002)]:
        a = [(m, rnd.uniform(-1, 1)) for m in rnd.sample(range(0, 2 * waves), waves)]
        show(f"{waves} random waves", n, a, d, L, T)
    show("triangle, 199 waves", 200, [(0, 0.5)] + [(m, 4 / (math.pi * m)**2) for m in range(1, 398, 2)], 0.01, 1.0, 1.0)

if __name__ == "__main__":
    main()
