"""Exact tests of the classification (`nonneg_iff`), in whole numbers, without rounding. Python standard library only.
Finite tests can only find mistakes. They prove nothing about all times."""
import math
from fractions import Fraction as F

def need(ok, text):
    if not ok: raise SystemExit("FAILED: " + text)

def levels(weights, last):
    """Yields (k, values times d^k, d) for the response to one push."""
    d = math.lcm(*(w.denominator for w in weights))
    a = [int(w * d) for w in weights]; n = len(a); mid = 2 * (d - sum(a))
    steps = [(tuple(s if j == i else 0 for j in range(n)), a[i]) for i in range(n) for s in (1, -1) if a[i]]
    old, now = {}, {(0,) * n: 1}
    for k in range(last + 1):
        yield k, now, d
        new = {x: mid * v for x, v in now.items()}
        for x, v in now.items():
            for s, w in steps:
                y = tuple(p + q for p, q in zip(x, s)); new[y] = new.get(y, 0) + w * v
        for x, v in old.items(): new[x] = new.get(x, 0) - d * d * v
        old, now = now, new

def good(weights):
    active = [w for w in weights if w > 0]
    return len(active) <= 1 or (len(active) == 2 and sum(active) == 1)
read = lambda text: [F(t) for t in text.split()]
clean = lambda v: {x: c for x, c in v.items() if c}

cases = [("1/4 1/4", 60, 3), ("2/5 2/5", 60, 2), ("1/10 2/10", 60, 4), ("35/100 64/100", 60, 3), ("1/100 2/100", 60, 15), ("1/2 1/4", 60, 2),
         ("1/101 99/101", 60, 13), ("1/2 1/2", 60, None), ("1/3 2/3", 60, None), ("1/101 100/101", 60, None), ("1", 60, None), ("3/10", 60, None),
         ("1/2 1/2 0", 24, None), ("3/10 0 0", 24, None), ("0 0", 24, None), ("1/3 1/3 1/3", 24, 2), ("8/10 1/10 1/10", 24, 4), ("1/10 1/10 1/10", 24, 4),
         ("1/4 1/4 1/4 1/4", 12, 2)]
print(f"{'weights':<18} {'theorem says':<18} {'first negative':>14} {'negative at':>20} {'last step without':>18}")
for text, last, first in cases:
    w = read(text); S = sum(w); bad = []
    for k, v, d in levels(w, last):
        if min(v.values()) < 0: bad.append(k)
        need(all(sum(map(abs, x)) <= k for x, c in v.items() if c), f"{text}: something outside |x| <= k")
        need(sum(v.values()) == (k + 1) * d**k, f"{text}: the values do not add up to k + 1")
        if S == 1: need(all((sum(x) - k) % 2 == 0 for x, c in v.items() if c), f"{text}: wrong parity at the largest timestep")
        if k == 2: need(F(v[(0,) * len(w)], d**2) == 4 * (1 - S)**2 + 2 * sum(t * t for t in w) - 1, f"{text}: value at the origin after two steps")
    need(not (good(w) and bad), f"{text}: contradicts the theorem")
    need((bad[0] if bad else None) == first, f"{text}: first negative step {bad[:1]}, expected {first}")
    calm = max(set(range(last + 1)) - set(bad), default=None)
    print(f"{text:<18} {'never negative' if good(w) else 'again and again':<18} {bad[0] if bad else '-':>14} {f'{len(bad)} of {last + 1} times':>20} "
          f"{calm if bad else '-':>18}", flush=True)

same = 0
for text in ("1/10 2/10", "1/3 2/3", "1/2 1/4"):              # exchanging the axes, and adding a direction with weight 0
    w = read(text)
    for (k, u, _), (_, v, _), (_, z, _) in zip(levels(w, 20), levels(w[::-1], 20), levels(w + [F(0)], 20)):
        need(clean(u) == {x[::-1]: c for x, c in clean(v).items()}, f"{text}: axes"); need(clean(z) == {x + (0,): c for x, c in clean(u).items()}, f"{text}: padding")
        same += 1
for text in ("1/3 1/3 1/3", "1/2 3/10 1/10", "1/10 1/5 3/10"):   # adding up along the third direction gives the plane with the first two weights
    w = read(text)
    for (k, u, d), (_, v, e) in zip(levels(w, 14), levels(w[:2], 14)):
        m = {}
        for x, c in u.items(): m[x[:2]] = m.get(x[:2], 0) + F(c, d**k)
        need(clean(m) == {x: F(c, e**k) for x, c in clean(v).items()}, f"{text}: sum along the third direction"); same += 1
print(f"support, sum k + 1, parity, axes, padding, sums along a direction: all exact ({same} pairs of levels compared)")
