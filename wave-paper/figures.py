"""Draws the two figures of the paper. Usage: python figures.py        (needs numpy and matplotlib)"""
import re, numpy as np
from pathlib import Path
import matplotlib; matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
here = Path(__file__).parent
src = (here / "checks.py").read_text(encoding="utf8"); exec(src[:src.index("# ------")] + src[src.index("def kernel"):src.index("pairs =")])
plt.rcParams.update({"font.size": 9, "font.family": "serif", "mathtext.fontset": "cm", "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42})
meta = {"Author": "codebydaksh", "Creator": None, "Producer": None, "CreationDate": None}
BLUE, RED = "#2a78d6", "#e34948"

n, R = 41, 42; cm = LinearSegmentedColormap.from_list("sign", [RED, "#f0efec", BLUE])
fig, ax = plt.subplots(1, 3, figsize=(7, 2.75), layout="constrained")
for x, (a, b, title) in zip(ax, ((.5, .5, r"$a=b=1/2$, sum $1$"), (.45, .45, r"$a=b=9/20$, sum $0.9$"), (.25, .25, r"$a=b=1/4$, sum $1/2$"))):
    P = kernel((a, b), n, 256); i = np.arange(-R, R + 1); v = P[np.ix_(i, i)] * n; v[np.abs(v) < 1e-9] = 0
    x.imshow((np.sign(v) * np.sqrt(np.abs(v))).T, origin="lower", extent=(-R-.5, R+.5, -R-.5, R+.5), cmap=cm, vmin=-1.6, vmax=1.6, interpolation="nearest", rasterized=True)
    neg = int((v < 0).sum()); x.set_title(title, fontsize=9); x.set_xlabel("no negative value" if not neg else f"{neg} negative points"); x.set_xticks([-40, 0, 40]); x.set_yticks([-40, 0, 40])
fig.savefig(here / "response.pdf", dpi=400, metadata=meta); print("response.pdf")

fig, ax = plt.subplots(figsize=(4.7, 2.75), layout="constrained")
def ratio(w, ns): return [float(np.abs(kernel(w, k, 256 if len(w) == 3 else 2 * k + 8)).sum()) / k for k in ns]
ns = [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 120]
for w, c, m, text in (((1/3,)*3, RED, "o", "three directions, sum 1"), ((.25, .25), "#eda100", "s", "two directions, sum 1/2"), ((.5, .5), BLUE, "^", "two directions, sum 1")):
    y = ratio(w, ns); ax.plot(ns, y, color=c, lw=1.8, marker=m, ms=4, label=text)
k = np.array([16, 120]); ax.plot(k, .62 * np.sqrt(k), color="#777", lw=1, ls="--"); ax.text(40, .62 * 40**.5 * 1.12, r"slope $\frac{1}{2}$", ha="right", color="#555")
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xticks([2, 5, 10, 20, 50, 100], ["2", "5", "10", "20", "50", "100"]); ax.set_yticks([1, 2, 3, 5], ["1", "2", "3", "5"]); ax.minorticks_off()
ax.set_xlabel(r"step $n$"); ax.set_ylabel(r"$\frac{1}{n}\sum_x|P_{n-1}(x)|$"); ax.legend(frameon=False, loc="upper left", fontsize=8); ax.grid(color="#e6e6e6", lw=.6); ax.set_axisbelow(True)
fig.savefig(here / "growth.pdf", metadata=meta); print("growth.pdf")
