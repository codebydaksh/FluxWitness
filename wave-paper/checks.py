"""Tests every numbered result of the paper by computer. Usage: python checks.py        (Python 3.9 or newer with numpy, about two minutes)
Parts 1 to 4 are exact, in whole numbers or fractions. Parts 5 to 9 use ordinary floating point.
A test can only find mistakes. Apart from part 3 nothing here proves anything."""
import math, time
from fractions import Fraction as F
from itertools import product
import numpy as np
start = time.time()
def need(ok, text):
    if not ok: raise SystemExit("FAILED: " + text)
def part(n, text): print(f"\n{n}. {text}", flush=True)

# ---------------------------------------------------------------- exact
def levels(weights, last):
    """(k, the values times d^k, d) for the response to one push, by the recurrence (1), in whole numbers."""
    d = math.lcm(*(w.denominator for w in weights)); a = [int(w * d) for w in weights]; n = len(a)
    old, now = {}, {(0,) * n: 1}
    for k in range(last + 1):
        yield k, now, d
        new = {x: 2 * (d - sum(a)) * v for x, v in now.items()}
        for x, v in now.items():
            for i in range(n):
                for s in (1, -1):
                    y = x[:i] + (x[i] + s,) + x[i+1:]; new[y] = new.get(y, 0) + a[i] * v
        for x, v in old.items(): new[x] = new.get(x, 0) - d * d * v
        old, now = now, new

part(1, "Theorems 1 and 2: which weights ever give a negative value, and from which step on every step has one")
def good(w): return sum(t > 0 for t in w) <= 1 or (sum(t > 0 for t in w) == 2 and sum(w) == 1)
cases = [("1/4 1/4", 60), ("1/10 2/10", 60), ("35/100 64/100", 60), ("1/2 1/4", 60), ("1/2 1/2", 60), ("1/3 2/3", 60), ("1", 60), ("3/10", 60), ("0 0", 20),
         ("1/2 1/2 0", 20), ("1/3 1/3 1/3", 20), ("8/10 1/10 1/10", 20), ("1/10 1/10 1/10", 20), ("1/4 1/4 1/4 1/4", 9)]
for text, last in cases:
    w = [F(t) for t in text.split()]; calm = []
    for k, v, d in levels(w, last):
        need(sum(v.values()) == (k + 1) * d**k, f"{text}: the values do not add up to k + 1")
        if min(v.values()) >= 0: calm.append(k)
    if good(w): need(len(calm) == last + 1, f"{text}: a negative value in a good case")
    else: need(calm[-1] <= last // 2, f"{text}: no negative value at a late step")
    print(f"   {text:<18} {'never negative, as proved' if good(w) else f'negative at every step from {calm[-1] + 1} to {last}'}", flush=True)

part(2, "Theorem 6: the values at the largest timestep are the squared entries of an orthogonal matrix")
def poly(p, q):  # product of two polynomials in X
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, s in enumerate(p):
        for j, t in enumerate(q): r[i + j] += s * t
    return r
for c, s in ((F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))):
    count = 0
    for k, v, d in levels([c * c, s * s], 12):
        for j in range(k + 1):
            p = [F(1)]                                    # (c X + s)^j (-s X + c)^(k-j), the image of X^j Y^(k-j)
            for _ in range(j): p = poly(p, [s, c])
            for _ in range(k - j): p = poly(p, [c, -s])
            for i in range(k + 1):
                square = p[i]**2 * F(math.comb(k, j), math.comb(k, i))
                need(F(v.get((i + j - k, i - j), 0), d**k) == square, f"square at step {k}"); count += 1
        need(all((x + y + k) % 2 == 0 and abs(x) + abs(y) <= k for (x, y), t in v.items() if t), "a value at another point")
    print(f"   a = {c * c}, b = {s * s}: {count} values up to step 12, all equal", flush=True)

part(3, "The two identities (5) and (7) of Section 5. Both sides have degree at most 3 in each variable, so equality at 4 x 4 x 4 points is a proof")
signs = list(product((1, -1), repeat=2))
for X, Y, Z in product(range(-1, 3), repeat=3):
    L = {(s, t): 1 + s*X + t*Y - s*t*Z for s, t in signs}; right = 1 - X*X - Y*Y - Z*Z - 2*X*Y*Z
    one = sum(math.prod(L[u] for u in signs if u != v) for v in signs)
    two = sum((1 - s*X) * (1 - t*Y) * (1 + s*t*Z) * L[s, t] for s, t in signs)
    need(one == 4 * right and two == 4 * right, "identity")
print("   both hold")

part(4, "Section 9: the picture in Vazquez's thesis (2002), plane, c dt = 0.632, n = 20")
for k, v, d in levels([F(632, 1000)**2] * 2, 19): pass
negative = sum(t < 0 for t in v.values()); need(negative == 88, "count"); print(f"   sum of weights {2 * .632**2:.2f}, {negative} points are negative")

# ---------------------------------------------------------------- floating point
def kernel(weights, n, N):
    """P_(n-1) on a periodic grid with N > 2n points per direction, by formula (2). Index 0 is the origin."""
    th = 2 * np.pi * np.fft.fftfreq(N); parts = [w * (1 - np.cos(th)) for w in weights]; parts[-1] = parts[-1][:N//2 + 1]
    e = parts[0]
    for p in parts[1:]: e = e[..., None] + p
    w = 2 * np.arcsin(np.sqrt(np.clip(e / 2, 0, 1))); s = np.sin(w)
    with np.errstate(all="ignore"): f = np.where(s > 1e-9, np.sin(n * w) / s, np.where(w < 1, n, (-1.0)**(n - 1) * n))
    return np.fft.irfftn(f, s=(N,) * len(weights), axes=tuple(range(len(weights))))
pairs = [(.25, .25), (.1, .3), (.35, .6), (.5, .25)]

part(5, "Lemma 8: the largest error of the formula over |x1|, |x2| <= 1.5 sqrt(n), times sqrt(n). It should stay bounded")
def L(a, b, n, x, y):
    A, B, C = (math.acos(1 - 2 * t) for t in (a, b, a + b)); p = (y*y/b - x*x/a) / n; q = (x*x/a + y*y/b) / n; s, t = (-1.0)**x, (-1.0)**y
    return 1 + s*np.sin(n*A - p*math.sin(A)/2) + t*np.sin(n*B + p*math.sin(B)/2) - s*t*np.cos(n*C + q*math.sin(C)/2)
for a, b in pairs:
    row = []
    for n in (100, 300, 900):
        P = kernel((a, b), n, 2048); r = int(1.5 * math.sqrt(n)); x, y = np.meshgrid(np.arange(-r, r+1), np.arange(-r, r+1), indexing="ij")
        row.append(float(np.abs(2 * math.pi * n * math.sqrt(a*b) * P[x, y] - L(a, b, n, x, y)).max()) * math.sqrt(n))
    need(row[-1] < 40, "the error does not fall"); print(f"   {a}, {b}:  " + ", ".join(f"n={n}: {v:.2f}" for n, v in zip((100, 300, 900), row)), flush=True)

part(6, "Theorem 3(a): n times the smallest value within distance 3 sqrt(n), the largest such number over all n from 100 to 180 and 900 to 903")
for a, b in pairs:
    row = []
    for ns, N in ((range(100, 181), 512), (range(900, 904), 2048)):
        worst = -9
        for n in ns:
            P = kernel((a, b), n, N); r = int(3 * math.sqrt(n)); i = np.arange(-r, r+1); worst = max(worst, n * float(P[np.ix_(i, i)].min()))
        need(worst < 0, f"{a}, {b}: a late step without a negative value"); row.append(worst)
    print(f"   {a}, {b}:  {row[0]:.3f} and {row[1]:.3f}   (negative every time)", flush=True)

part(7, "Theorem 3(b): the four fixed points, all steps n from 1 to 250. Longest wait for the next negative value at the best of them")
sites = [(0, 0), (1, 0), (0, 1), (1, 1)]
for a, b in pairs:
    neg = {x: [] for x in sites}
    for n in range(1, 251):
        P = kernel((a, b), n, 512)
        for x in sites:
            if P[x] < -1e-9: neg[x].append(n)
    wait, where = min((max(np.diff([0] + v + [251])), x) for x, v in neg.items() if v)
    need(wait < 60, "no short wait"); print(f"   {a}, {b}:  point {where}, never more than {wait} steps", flush=True)

part(8, "Theorems 3(c) and 4, plane: absolute sum / n, and share of the points |x1|+|x2| < n with 2 pi n sqrt(ab) P <= -1/4")
for a, b in pairs + [(.5, .5)]:
    row = []
    for n, N in ((100, 512), (400, 1024), (1000, 2048)):
        P = kernel((a, b), n, N); need(abs(P.sum() - n) < 1e-6 * n, "sum")
        row.append((float(np.abs(P).sum()) / n, int((2 * math.pi * n * math.sqrt(a*b) * P <= -.25).sum()) / (2 * n * n)))
    print(f"   {a}, {b}:  " + "   ".join(f"n={n}: {u:.4f}, {100*v:4.1f}%" for n, (u, v) in zip((100, 400, 1000), row)), flush=True)
    need(abs(row[-1][0] - 1) < 1e-6 if a + b == 1 else 1.05 < row[-1][0] < 1.3 and row[-1][1] > .02, "size or share")

row = [max(float(np.abs(kernel(((1 - m/n**2) * u, (1 - m/n**2) * (1 - u)), n, N)).sum()) / n for m in (3, 4, 5, 6, 8)) for u in (.5, .3) for n, N in ((100, 256), (300, 1024))]
need(max(row) < 1.35, "size just below the largest timestep"); print(f"   just below the largest timestep, 1 - a - b of size 5/n^2: up to {max(row):.3f}", flush=True)

part(9, "Theorem 4, three directions: absolute sum / n^(3/2)")
for w in ((1/3, 1/3, 1/3), (.2, .3, .4), (.1, .1, .1)):
    row = [float(np.abs(kernel(w, n, N)).sum()) / n**1.5 for n, N in ((30, 64), (60, 128), (120, 256))]
    need(max(row) < 2 * min(row), "wrong growth"); print(f"   {w[0]:.2f}, {w[1]:.2f}, {w[2]:.2f}:  " + ", ".join(f"n={n}: {v:.3f}" for n, v in zip((30, 60, 120), row)), flush=True)
print(f"\nAll tests passed, {time.time() - start:.0f} seconds.")
