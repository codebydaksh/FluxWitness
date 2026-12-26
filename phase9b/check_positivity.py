"""Exact checks of the response of the wave scheme to one push. Python standard library only, fractions, no rounding.
1. At a + b = 1 every value is the square formula of `planePush_square`.
2. For any a, b the third layer from the front is the formula of `planePush_layers`.
3. For a + b < 1: the first step count at which a negative value appears."""
from fractions import Fraction as F
from math import comb, factorial

def mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i + j] += x * y
    return r
def power(p, n):
    r = [F(1)]
    for _ in range(n): r = mul(r, p)
    return r
def levels(steps):
    """steps: dict offset -> coefficient. Yields the values k steps after the push."""
    A, B = {}, {(0,) * len(next(iter(steps))): F(1)}
    while True:
        yield B
        C = {}
        for x, v in B.items():
            for d, co in steps.items():
                t = tuple(i + j for i, j in zip(x, d)); C[t] = C.get(t, 0) + co * v
        for t, v in A.items(): C[t] = C.get(t, 0) - v
        A, B = B, C
def scheme(weights):
    n = len(weights); s = {(0,) * n: 2 * (1 - sum(weights))}
    for i, w in enumerate(weights):
        for d in (1, -1): s[tuple(d if j == i else 0 for j in range(n))] = w
    return s

total = 0
for c, s, K in ((F(3, 5), F(4, 5), 16), (F(5, 13), F(12, 13), 14), (F(8, 17), F(15, 17), 14)):
    for k, B in zip(range(K + 1), levels(scheme((c * c, s * s)))):
        W = {}
        for p in range(k + 1):
            q = k - p; P = mul(power([s, c], p), power([c, -s], q))
            for j in range(k + 1):
                W[(q - j, j - p)] = F(factorial(j) * factorial(k - j), factorial(p) * factorial(q)) * P[j]**2
        assert len(W) == (k + 1)**2
        for x in set(B) | set(W):
            assert B.get(x, 0) == W.get(x, 0); total += 1
print(f"square formula: {total} values compared exactly, all equal")

count = 0
for a, b in ((F(2, 5), F(1, 2)), (F(1, 10), F(3, 5)), (F(1, 3), F(1, 3)), (F(7, 10), F(29, 100))):
    for k, B in zip(range(12), levels(scheme((a, b)))):
        for m in range(k - 1):
            n = k - 2 - m
            v = comb(m + n, m) * a**m * b**n * (k - 1) * (k * (a * a / (m + 1) + b * b / (n + 1) + 2 * (1 - a - b)**2) - 1)
            assert B[(m, n)] == v; count += 1
print(f"third layer: {count} values compared exactly, all equal")

def first_negative(weights, K):
    for k, B in zip(range(K + 1), levels(scheme(weights))):
        if min(B.values()) < 0: return k
    return None
print("steps after the push until the first negative value (two dimensions, a : b = share : 1 - share)")
print("a + b   " + "".join(f"{str(s):>8}" for s in (F(1, 2), F(2, 5), F(3, 10), F(1, 5))))
for t in (F(1), F(99, 100), F(9, 10), F(3, 5), F(2, 5), F(1, 5)):
    row = [first_negative((t * s, t * (1 - s)), 14) for s in (F(1, 2), F(2, 5), F(3, 10), F(1, 5))]
    print(f"{str(t):<8}" + "".join(f"{'none' if r is None else r:>8}" for r in row))
print("largest timestep, more dimensions")
for w, K in (((F(1, 3),) * 3, 6), ((F(1, 2), F(1, 3), F(1, 6)), 10), ((F(3, 5), F(3, 10), F(1, 10)), 14), ((F(1, 4),) * 4, 6)):
    print("  weights", ", ".join(map(str, w)) + ":", first_negative(w, K))
print("one dimension, any a (0.1 to 1):", {first_negative((F(i, 10),), 14) for i in range(1, 11)})
