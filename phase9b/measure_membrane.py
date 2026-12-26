"""Measured total errors against the bounds of `membrane_error` and `wave_error_sharp`.
Exact solutions are computed in 200-bit arithmetic. Python standard library only.
Usage, from phase9b/:   lake build runmembrane @fluxwitness_phase9/runwave   then   python measure_membrane.py"""
import math, random, subprocess, sys
from fractions import Fraction as F
from pathlib import Path
here = Path(__file__).parent
sys.path.insert(0, str(here.parent / "phase4"))
from measure_series import PI, bits, cos, fix, real
end = ".exe" if sys.platform == "win32" else ""
plane_exe = here / ".lake" / "build" / "bin" / ("runmembrane" + end)
line_exe = here.parent / "phase9" / ".lake" / "build" / "bin" / ("runwave" + end)
U53 = F(1, 2**53)
sin = lambda x: cos(fix(x - PI / 2))
def root(x):
    return F(math.isqrt(int(x * 2**400)), 2**200)
def run(exe, head, blocks):
    text = "\n".join(map(str, head + [bits(x) for b in blocks for x in b])) + "\n"
    out = subprocess.run([str(exe)], input=text, capture_output=True, text=True, check=True).stdout.split()
    return [real(int(x)) for x in out]

def membrane(name, a, b, K, modes, r):
    """Periodic unit square, speeds c1, c2 with (c1 dt a)^2 = r and (c2 dt b)^2 = 1 - r and c1 = 1.
    modes: list of (m, n, coefficient) for cos(2 pi m x) cos(2 pi n y) cos(nu t), released at rest."""
    r = F(r); q = 1 - r
    dt = fix(root(r) / a); c2 = fix(root(q) / b / dt)
    cx = {m: [cos(PI * m * (2 * i + 1) / a) for i in range(a)] for m, _, _ in modes}
    cy = {n: [cos(PI * n * (2 * j + 1) / b) for j in range(b)] for _, n, _ in modes}
    nu = [fix(2 * PI * root(F(m)**2 + (c2 * n)**2)) for m, n, _ in modes]
    def field(t):
        ct = [F(B) * cos(fix(v * t)) for v, (_, _, B) in zip(nu, modes)]
        return [sum((w * cx[m][i] * cy[n][j] for w, (m, n, _) in zip(ct, modes)), F(0)) for i in range(a) for j in range(b)]
    f = field(F(0)); u = [float(x) for x in f]
    assert F(float(r)) + F(float(q)) == 1
    out = run(plane_exe, [a, b, K, bits(float(r)), bits(float(q))], [[0.0] * (a * b), u])
    err = max(abs(x - y) for x, y in zip(out, field(K * dt)))
    S = lambda g: sum((abs(F(B)) * g(m, n, v) for v, (m, n, B) in zip(nu, modes)), F(0))
    A = S(lambda m, n, v: 1)
    tau = dt**4 * S(lambda m, n, v: v**4) / 12 + r / F(a)**4 * S(lambda m, n, v: (2 * PI * m)**4) / 12 \
        + q / F(b)**4 * S(lambda m, n, v: (2 * PI * n)**4) / 12
    eps = max(abs(F(x) - y) for x, y in zip(u, f))
    E = eps + K * (2 * eps + tau / 2) + F(K * (K - 1), 2) * tau
    bound = E + 18 * K * (K + 1) * (A + E) * U53
    assert err <= bound, "bound violated"
    print(f"{name:<30} {a:>4}x{b:<4} {K:>5} {float(K * dt):>6.2f} {float(err):>10.3e} {float(bound):>10.3e} {100 * float(err / bound):>6.1f}%", flush=True)

def string(name, N, K, courant, shape, push=(), drift=0.0):
    """String of length 1, speed 1, as in phase9/measure_wave.py, with the old and the sharp bound."""
    h = F(1, N); dt = F(courant) * h; r = float(dt**2 / h**2) * (1 - drift); a = F(r)
    waves = sorted({m for m, _ in shape} | {m for m, _ in push})
    table = {m: [sin(PI * (m * i % (2 * N)) / N) for i in range(N + 1)] for m in waves}
    at = lambda coef: [sum((F(b) * table[m][i] for m, b in coef), F(0)) for i in range(N + 1)]
    f, g = at(shape), at(push)
    u = [float(x) for x in f]; u[0] = u[N] = 0.0
    w = [float(dt * x) for x in g]
    out = run(line_exe, [N + 1, K, bits(r)], [w, u])
    T = K * dt
    exact = at([(m, fix(F(b) * cos(m * PI * T))) for m, b in shape] + [(m, fix(F(b) * sin(m * PI * T) / (m * PI))) for m, b in push])
    err = max(abs(x - y) for x, y in zip(out, exact))
    D = lambda coef, j: sum((abs(F(b)) * (m * PI)**j for m, b in coef), F(0))
    F2, F4, G2, G3, G4 = D(shape, 2), D(shape, 4), D(push, 1), D(push, 2), D(push, 3)
    A = max(D(shape, 0) + sum((abs(F(b)) / (m * PI) for m, b in push), F(0)), max(abs(F(x)) for x in w))
    eps = max(abs(F(x) - y) for x, y in zip(u, f)); om = max(abs(F(x) - dt * y) for x, y in zip(w, g))
    gap = abs(dt**2 - a * h**2)
    def total(first, step):
        E = eps + K * (2 * eps + om + first) + F(K * (K - 1), 2) * step
        return E + 25 * K * (K + 1) * (A + E) * U53
    four = (dt**4 + a * h**4) * (F4 + G4); near = dt**2 * abs(h**2 - dt**2)
    old = total(gap * F2 / 2 + dt**3 * G3 / 6 + four / 24, gap * (F2 + G2) + four / 12)
    new = total(gap * F2 / 2 + near * F4 / 24 + dt**3 * G3 / 6, gap * (F2 + G2) + near * (F4 + G4) / 12)
    assert err <= new, "bound violated"
    print(f"{name:<30} {N:>5} {K:>6} {float(courant):>6.3f} {float(err):>10.3e} {float(old):>10.3e} {float(new):>10.3e} {100 * float(err / new):>6.1f}%", flush=True)

print(f"{'membrane':<30} {'cells':>8} {'steps':>5} {'time':>6} {'measured':>10} {'bound':>10} {'ratio':>7}")
half = F(1, 2)
for n in (16, 32, 64, 128):
    membrane("one wave along x", n, n, n, [(1, 0, 1.0)], half)
for n in (32, 64, 128):
    membrane("three waves", n, n, n, [(1, 0, 1.0), (1, 2, 0.5), (3, 1, 0.25)], half)
membrane("different speeds, r = 1/4", 48, 64, 64, [(1, 1, 1.0), (2, 0, 0.5)], F(1, 4))
membrane("wave along the diagonal", 32, 32, 1000, [(1, 1, 1.0)], half)
print()
print(f"{'string':<30} {'cells':>5} {'steps':>6} {'CFL':>6} {'measured':>10} {'old bound':>10} {'new bound':>10} {'ratio':>7}")
one = [(1, 1.0)]; four = [(1, 1.0), (2, -0.5), (3, 0.25)]
for c in (F(1, 2), F(4, 5), F(9, 10), F(99, 100), F(1)):
    string("one sine", 200, 200, c, one)
string("one sine, long run", 200, 20000, F(4, 5), one)
string("three sines", 100, 1000, F(1), four)
string("three sines", 100, 30000, F(1), four)
string("push only", 10, 1, F(1), [], [(1, 1.0)])
string("push only", 200, 200, F(1), [], [(1, 1.0)])
string("push only", 200, 200, F(4, 5), [], [(1, 1.0)])
string("high wave, m = 40", 400, 400, F(9, 10), [(40, 1.0)])
string("stored parameter off by 1e-6", 200, 200, F(9, 10), one, drift=1e-6)
