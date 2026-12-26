"""Measured total error of the wave program against the bound of `wave_error`.
Exact solutions are computed in 200-bit arithmetic. Python standard library only.
Usage, from phase9/:   lake build runwave   then   python measure_wave.py"""
import math, random, subprocess, sys
from fractions import Fraction as F
from pathlib import Path
here = Path(__file__).parent
sys.path.insert(0, str(here.parent / "phase4"))
from measure_series import PI, bits, cos, fix, real
exe = here / ".lake" / "build" / "bin" / ("runwave.exe" if sys.platform == "win32" else "runwave")
sin = lambda x: cos(fix(x - PI / 2))
U53 = F(1, 2**53)

def string(name, N, K, courant, shape, push=()):
    """String of length 1, wave speed 1. shape, push: lists of (wave number, coefficient). courant = c dt / h."""
    h = F(1, N); dt = F(courant) * h; r = float(dt**2 / h**2); a = F(r)
    assert 0 <= a <= 1
    waves = sorted({m for m, _ in shape} | {m for m, _ in push})
    table = {m: [sin(PI * (m * i % (2*N)) / N) for i in range(N + 1)] for m in waves}   # sin(m pi x)
    at = lambda coef: [sum((F(b) * table[m][i] for m, b in coef), F(0)) for i in range(N + 1)]
    f, g = at(shape), at(push)
    u = [float(x) for x in f]; u[0] = u[N] = 0.0
    w = [float(dt * x) for x in g]
    text = "\n".join(map(str, [N + 1, K] + [bits(x) for x in [r] + w + u])) + "\n"
    out = [real(int(x)) for x in subprocess.run([str(exe)], input=text, capture_output=True, text=True, check=True).stdout.split()]
    assert len(out) == N + 1
    T = K * dt
    end = [(m, F(b) * cos(m * PI * T)) for m, b in shape] + [(m, F(b) * sin(m * PI * T) / (m * PI)) for m, b in push]
    exact = at([(m, fix(b)) for m, b in end])
    err = max(abs(x - y) for x, y in zip(out, exact))
    D = lambda coef, j: sum((abs(F(b)) * (m * PI)**j for m, b in coef), F(0))
    F2, F4, G2, G3, G4 = D(shape, 2), D(shape, 4), D(push, 1), D(push, 2), D(push, 3)
    A = max(D(shape, 0) + sum((abs(F(b)) / (m * PI) for m, b in push), F(0)), max(abs(F(x)) for x in w))
    eps0 = max(abs(F(x) - y) for x, y in zip(u, f)); omega = max(abs(F(x) - dt * y) for x, y in zip(w, g))
    gap = abs(dt**2 - a * h**2); four = (dt**4 + a * h**4) * (F4 + G4)
    first = gap * F2 / 2 + dt**3 * G3 / 6 + four / 24
    step = gap * (F2 + G2) + four / 12
    E = eps0 + K * (2 * eps0 + omega + first) + F(K * (K - 1), 2) * step
    rounding = 25 * K * (K + 1) * (A + E) * U53
    assert err <= E + rounding, "bound violated"
    print(f"{name:<34} {N:>5} {K:>7} {float(courant):>5.2f} {float(T):>6.2f} {float(err):>10.3e} {float(E + rounding):>10.3e} "
          f"{100 * float(err / (E + rounding)):>5.1f}%   {float(rounding):.1e}", flush=True)

print(f"{'string':<34} {'cells':>5} {'steps':>7} {'CFL':>5} {'time':>6} {'measured':>10} {'bound':>10} {'ratio':>6}   rounding part")
for N in (50, 100, 200, 400):
    string("one sine", N, N, F(4, 5), [(1, 1.0)])
for N in (100, 200, 400):
    string("four waves with a push", N, N, F(4, 5), [(1, 1.0), (2, -0.5), (3, 0.25)], [(1, 1.0), (4, 2.0)])
random.seed(9)
rough = [(m, random.uniform(-1, 1) / m**3) for m in range(1, 13)]
string("12 random waves", 400, 1000, F(1, 2), rough)
string("12 random waves", 800, 1600, F(9, 10), rough)
string("one sine, long run", 200, 20000, F(4, 5), [(1, 1.0)])
string("largest step, CFL = 1", 100, 1000, F(1), [(1, 1.0)])
string("largest step, CFL = 1", 100, 30000, F(1), [(1, 1.0), (2, -0.5), (3, 0.25)])
