"""Measured total error of the Phase 7 solvers against the bounds of `line_error`, `plane_error` and `burgers_error`.
Exact solutions are computed in 200-bit arithmetic. Python standard library only.
Usage, from phase7/:   lake build runequations   then   python measure_equations.py"""
import math, random, subprocess, sys
from fractions import Fraction as F
from pathlib import Path
here = Path(__file__).parent
sys.path.insert(0, str(here.parent / "phase4"))
from measure_series import PI, bits, cos, exp, fix, real
exe = here / ".lake" / "build" / "bin" / ("runequations.exe" if sys.platform == "win32" else "runequations")
sin = lambda x: cos(fix(x - PI / 2))
U53 = F(1, 2**53)

def run(head, floats):
    text = "\n".join(map(str, head + [bits(x) for x in floats])) + "\n"
    out = [real(int(x)) for x in subprocess.run([str(exe)], input=text, capture_output=True, text=True, check=True).stdout.split()]
    assert len(out) == head[1] * (head[2] if head[0] == 2 else 1)
    return out

def report(name, cells, K, err, bound):
    assert err <= bound, "bound violated"
    print(f"{name:<38} {cells:>7} {K:>6} {float(err):>10.3e} {float(bound):>10.3e}  {100*float(err/bound):.0f}%", flush=True)

def line(name, n, T, D, a, kap, exact, A, B2, B4, Btt, D0, a0, share=0.8):
    """Coefficients are functions of x on [0, 1]. No source."""
    h, xs = F(1, n), [F(2*i + 1, 2*n) for i in range(n)]
    c = [(D(x), max(a(x), F(0)), max(-a(x), F(0)), kap(x)) for x in xs]
    peak = max(2*d/h**2 + (p + m)/h + k for d, p, m, k in c)
    K = math.ceil(F(T) * peak / F(share)); tau = F(T) / K
    ideal = [[tau*(d/h**2 + m/h) for d, p, m, k in c], [tau*(d/h**2 + p/h) for d, p, m, k in c], [tau*k for d, p, m, k in c]]
    w = [[float(x) for x in r] for r in ideal]
    assert all(min(F(r[i]) for r in w) >= 0 and sum(F(r[i]) for r in w) <= 1 for i in range(n))
    omega = max(abs(F(x) - y) for r, s in zip(w, ideal) for x, y in zip(r, s))
    u0 = [exact(x, F(0)) for x in xs]; start = [float(x) for x in u0]
    out = run([1, n, K], w[0] + w[1] + w[2] + [0.0]*n + start)
    eps0 = max(abs(F(s) - y) for s, y in zip(start, u0))
    err = max(abs(o - exact(x, F(T))) for o, x in zip(out, xs))
    E = eps0 + K * (tau**2*Btt/2 + tau*(D0*h**2*B4/12 + a0*h*B2/2) + 6*omega*A)
    report(name, n, K, err, E + 64*K*(A + E)*U53)

def plane(name, a, b, Lx, Ly, D, T):
    hx, hy, k, l = F(Lx)/a, F(Ly)/b, fix(2*PI/Lx), fix(2*PI/Ly)
    K = math.ceil(F(T) * 2*D*(1/hx**2 + 1/hy**2) / F(9, 10)); tau = F(T)/K
    ip, iq = tau*D/hx**2, tau*D/hy**2; p, q = float(ip), float(iq); omega = max(abs(F(p) - ip), abs(F(q) - iq))
    cx, cy = [cos(fix(k*hx*F(2*i+1, 2))) for i in range(a)], [cos(fix(l*hy*F(2*j+1, 2))) for j in range(b)]
    lam = D*(k*k + l*l); decay = exp(-lam*T)
    u0 = [x*y for x in cx for y in cy]; start = [float(x) for x in u0]
    out = run([2, a, b, K], [p, q] + start)
    eps0 = max(abs(F(s) - y) for s, y in zip(start, u0)); err = max(abs(o - decay*y) for o, y in zip(out, u0))
    E = eps0 + K*(tau**2*lam**2/2 + tau*D*(hx**2*k**4/12 + hy**2*l**4/12) + 8*omega)
    report(name, f"{a}x{b}", K, err, E + 44*K*(1 + E)*U53)

def burgers(name, n, T, share):
    """U(x, 0) = 2 + sin(2 pi x)/2. Smooth until 1/pi = 0.318."""
    h, A, m0, T = F(1, n), F(5, 2), F(3, 2), F(T)
    f = lambda y: 2 + sin(fix(2*PI*y))/2
    def exact(x, t):                       # solve U = f(x - U t) by Newton's method
        v = fix(f(x))
        for _ in range(12):
            y = x - v*t; g = v - f(y); v = fix(v - g/(1 + t*PI*cos(fix(2*PI*y))))
        assert abs(v - f(x - v*t)) < F(1, 2**150)
        return v
    B1 = PI/(1 - PI*T); B2 = 2*PI**2/(1 - PI*T)**3; Btt = 2*A*B1**2 + A**2*B2
    K = math.ceil(T*n*A/F(share)); c = float(T/K/h); fc = F(c)
    xs = [F(2*i + 1, 2*n) for i in range(n)]
    u0 = [f(x) for x in xs]; start = [float(x) for x in u0]
    out = run([3, n, K], [c] + start)
    tau = h*fc; end = K*tau; growth = exp(K*fc*h*B1)
    eps0 = max(abs(F(s) - y) for s, y in zip(start, u0)); err = max(abs(o - exact(x, end)) for o, x in zip(out, xs))
    parts = eps0 + K*(tau**2*Btt/2 + tau*A*h*B2/2)
    E = growth*(parts + K*10*U53*(A + m0))
    assert E <= m0 and fc*(A + E) <= 1 and end <= T*(1 + F(1, 2**40)), "conditions of the theorem not met"
    report(name, n, K, err, E)

def stress(samples=200000):
    """Largest one-cell rounding error seen, against the constant computed by Lean."""
    r = random.Random(7); worst = {"line": F(0), "plane": F(0), "Burgers": F(0)}
    for _ in range(samples):
        p, m, g = (r.random() for _ in range(3)); s, u, l, e, n = (r.uniform(-1, 1) if r.random() < .5 else r.choice([-1, 1])*(1 - r.random()*1e-3) for _ in range(5))
        P, Q, G, S, V, W, X, Y = map(F, (p, m, g, s, u, l, e, n))
        worst["line"] = max(worst["line"], abs(F(u + (p*(e - u) - m*(u - l)) - g*u + s) - (V + (P*(X - V) - Q*(V - W)) - G*V + S)))
        h, q = p/2, m/2; H, R = F(h), F(q)
        worst["plane"] = max(worst["plane"], abs(F(u + (h*((s - u) + (l - u)) + q*((e - u) + (n - u)))) - (V + (H*((S - V) + (W - V)) + R*((X - V) + (Y - V))))))
        worst["Burgers"] = max(worst["Burgers"], abs(F(u - p*u*(u - l)) - (V - P*V*(V - W))))
    for k, c in [("line", 32), ("plane", 22), ("Burgers", 10)]:
        v = float(worst[k] / U53); assert v <= c; print(f"one cell, {k:<8} largest seen {v:5.2f}   computed by Lean {c}")

if __name__ == "__main__":
    print(f"{'equation':<38} {'cells':>7} {'steps':>6} {'measured':>10} {'bound':>10}  measured/bound")
    k = fix(2*PI)
    def wave(D, a, kap):
        lam, om = D*k*k + kap, a*k
        return dict(D=lambda x: D, a=lambda x: a, kap=lambda x: kap, exact=lambda x, t: exp(-lam*t)*cos(fix(k*x - om*t)),
                    A=1, B2=k**2, B4=k**4, Btt=(lam + abs(om))**2, D0=D, a0=abs(a))
    line("heat with cooling", 50, F(1, 10), **wave(F(1, 10), F(0), F(2)))
    line("heat with cooling", 100, F(1, 10), **wave(F(1, 10), F(0), F(2)))
    line("transport with diffusion", 100, F(1, 4), **wave(F(1, 50), F(1), F(0)))
    line("transport with diffusion, moving left", 200, F(1, 4), **wave(F(1, 50), F(-1), F(0)))
    phi, d1, d2 = (lambda x: 2 + cos(fix(k*x))), (lambda x: -k*sin(fix(k*x))), (lambda x: -k*k*cos(fix(k*x)))
    D, a = (lambda x: (1 + sin(fix(k*x))/2)/100), (lambda x: cos(fix(k*x))/10)
    kap = lambda x: 1 + (D(x)*d2(x) - a(x)*d1(x))/phi(x)
    for n in (50, 100):
        line("variable coefficients, all three", n, F(1, 2), D, a, kap, lambda x, t: exp(-t)*phi(x), 3, k**2, k**4, 3, F(3, 200), F(1, 10))
    plane("heat, two dimensions", 24, 30, F(1), F(2), F(1, 10), F(1, 10))
    plane("heat, two dimensions", 48, 60, F(1), F(2), F(1, 10), F(1, 10))
    burgers("Burgers, smooth", 200, F(1, 20), F(3, 5))
    burgers("Burgers, smooth", 400, F(1, 20), F(3, 5))
    burgers("Burgers, smooth", 800, F(1, 10), F(3, 5))
    stress()
