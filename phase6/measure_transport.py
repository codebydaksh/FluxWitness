"""Measured total error of the Lean transport solver against the bound of `transport_error`.
Everything except the solver run is computed in 200-bit arithmetic. Python standard library only.
Usage, from phase6/:   lake build runtransport   then   python measure_transport.py"""
import math, subprocess, sys
from fractions import Fraction as F
from pathlib import Path
here = Path(__file__).parent
sys.path.insert(0, str(here.parent / "phase4"))
from measure_series import PI, bits, cos, fix, real
exe = here / ".lake" / "build" / "bin" / ("runtransport.exe" if sys.platform == "win32" else "runtransport")

def measure(n, courant, waves, L, a, T):
    """Profile 1 + sum of b cos(2 pi m x / L) over (m, b) in waves. Equal steps with Courant number at most `courant`."""
    K = math.ceil(a * T * n / L / courant - 1e-9)
    c = a * T * n / L / K
    start = [1 + sum(b * math.cos(2 * math.pi * m * (i + 0.5) / n) for m, b in waves) for i in range(n)]
    text = "\n".join(map(str, [n, K] + [bits(c)] * K + [bits(x) for x in start])) + "\n"
    out = [real(int(x)) for x in subprocess.run([str(exe)], input=text, capture_output=True, text=True, check=True).stdout.split()]
    assert len(out) == n
    fc, FL, h = F(c), F(L), F(L) / n
    assert 0 <= fc <= 1
    f = lambda x: 1 + sum(F(b) * cos(fix(2 * PI * m * x / FL)) for m, b in waves)
    k = [(2 * PI * m / FL, abs(F(b))) for m, b in waves]
    B1, B2, A = sum(b * w for w, b in k), sum(b * w * w for w, b in k), 1 + sum(b for _, b in k)
    eps0 = max(abs(F(start[i]) - f((i + F(1, 2)) * h)) for i in range(n))
    err = max(abs(out[i] - f((i + F(1, 2)) * h - F(a) * F(T))) for i in range(n))
    E = eps0 + h * h * B2 / 2 * K * fc * (1 - fc)
    rounding = 12 * K * (A + E) / 2**53
    bound = E + B1 * abs(h * K * fc - F(a) * F(T)) + rounding
    assert err <= bound, "bound violated"
    return K, c, float(err), float(bound)

if __name__ == "__main__":
    print(f"{'profile':<12} {'cells':>5} {'steps':>6} {'Courant':>8} {'measured':>10} {'bound':>10}  measured/bound")
    one, three = [(1, 0.5)], [(1, 0.5), (2, -0.25), (5, 0.1)]
    for name, n, co, w, L, a, T in [("one wave", 100, 0.5, one, 1.0, 1.0, 0.25), ("one wave", 200, 0.5, one, 1.0, 1.0, 0.25),
            ("one wave", 400, 0.5, one, 1.0, 1.0, 0.25), ("one wave", 400, 0.9, one, 1.0, 1.0, 0.25),
            ("one wave", 256, 1.0, one, 1.0, 1.0, 1.0), ("three waves", 200, 0.8, three, 3.0, 0.7, 1.5),
            ("three waves", 800, 0.3, three, 1.0, 2.0, 0.1)]:
        K, c, e, b = measure(n, co, w, L, a, T)
        print(f"{name:<12} {n:>5} {K:>6} {c:>8.4f} {e:>10.3e} {b:>10.3e}  {100*e/b:.0f}%", flush=True)
