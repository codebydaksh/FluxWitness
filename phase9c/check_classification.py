"""Exact test of the classification (`nonneg_iff`), in fractions, without rounding. Python standard library only.
For each choice of weights: the first time with a negative value, and how many of the first times have one."""
import sys
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent.parent / "phase9b"))

def scan(weights, last):
    """Times k <= last at which some value of the response is negative. Whole numbers: values times d^k."""
    d = 1
    for w in weights: d = d * w.denominator // __import__("math").gcd(d, w.denominator)
    a = [int(w * d) for w in weights]; n = len(a); mid = 2 * (d - sum(a))
    steps = [(tuple(s if j == i else 0 for j in range(n)), a[i]) for i in range(n) for s in (1, -1) if a[i]]
    old, now, bad = {}, {(0,) * n: 1}, []
    for k in range(last + 1):
        if min(now.values()) < 0: bad.append(k)
        new = {x: mid * v for x, v in now.items()}
        for x, v in now.items():
            for s, w in steps:
                y = tuple(p + q for p, q in zip(x, s)); new[y] = new.get(y, 0) + w * v
        for x, v in old.items(): new[x] = new.get(x, 0) - d * d * v
        old, now = now, new
    return bad

def good(weights):
    active = [w for w in weights if w > 0]
    return len(active) <= 1 or (len(active) == 2 and sum(active) == 1)

cases = [("1/4 1/4", 60), ("2/5 2/5", 60), ("1/10 2/10", 60), ("35/100 64/100", 60), ("1/100 2/100", 60), ("1/2 1/4", 60), ("1/101 99/101", 60),
         ("1/2 1/2", 60), ("1/3 2/3", 60), ("1/101 100/101", 60), ("1", 60), ("3/10", 60), ("1/2 1/2 0", 24), ("3/10 0 0", 24),
         ("1/3 1/3 1/3", 24), ("8/10 1/10 1/10", 24), ("1/10 1/10 1/10", 24), ("1/4 1/4 1/4 1/4", 12)]
print(f"{'weights':<18} {'theorem says':<18} {'first negative':>14} {'negative at':>22}")
for text, last in cases:
    w = [F(t) for t in text.split()]
    bad = scan(w, last)
    assert not (good(w) and bad), "contradicts the theorem"
    print(f"{text:<18} {'never negative' if good(w) else 'again and again':<18} {bad[0] if bad else '-':>14} {f'{len(bad)} of {last + 1} times':>22}", flush=True)
    assert good(w) or bad, "no negative value found yet"
