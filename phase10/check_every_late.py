"""Exact tests of `negative_every_late`, in whole numbers, without rounding. Python standard library only.
Finite tests can only find mistakes. They prove nothing about all late steps."""
from fractions import Fraction as F
import math

def steps_without(weights, last):
    """The steps up to `last` where no value is negative."""
    d = math.lcm(*(w.denominator for w in weights)); a = [int(w * d) for w in weights]; mid = 2 * (d - sum(a)); n = len(a)
    # symmetric in every direction: only the points with all coordinates >= 0 are kept
    old, now, calm = {}, {(0,) * n: 1}, []
    for k in range(last + 1):
        if k and min(now.values()) >= 0 or k == 0: calm.append(k)
        new = {}
        for x in {y for x in now for y in [x] + [x[:i] + (x[i] + 1,) + x[i+1:] for i in range(n)]}:
            v = mid * now.get(x, 0) - d * d * old.get(x, 0)
            for i in range(n):
                v += a[i] * (now.get(x[:i] + (x[i] + 1,) + x[i+1:], 0) + now.get(x[:i] + (abs(x[i] - 1),) + x[i+1:], 0))
            new[x] = v
        old, now = now, new
    return calm

cases = [("1/4 1/4", 160), ("2/5 2/5", 160), ("1/10 2/10", 160), ("35/100 64/100", 160), ("1/100 2/100", 160), ("1/2 1/4", 160), ("1/101 99/101", 160),
         ("1/1000 1/1000", 120), ("499/1000 500/1000", 120), ("1/3 1/3 1/3", 36), ("8/10 1/10 1/10", 36), ("1/10 1/10 1/10", 36), ("1/5 1/5 9/10", 24)]
print(f"{'weights':<20} {'steps tried':>11}   steps without a negative value")
for text, last in cases:
    calm = steps_without([F(t) for t in text.split()], last)
    print(f"{text:<20} {last:>11}   0 to {calm[-1]}" if calm == list(range(len(calm))) else f"{text:<20} {last:>11}   {calm}", flush=True)
    if calm[-1] > last // 2: raise SystemExit("FAILED: no negative value at a late step")
for text in ("1/2 1/2", "1/3 2/3"):
    if steps_without([F(t) for t in text.split()], 60) != list(range(61)): raise SystemExit("FAILED: a good case has a negative value")
print("two directions at the largest timestep: no negative value in 60 steps, as proved")
