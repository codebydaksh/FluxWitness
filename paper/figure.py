"""Draws convergence.pdf from refinement.csv and the wave factors. Needs numpy and matplotlib."""
import csv, math
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
plt.rcParams.update({"font.family": "serif", "font.serif": ["Latin Modern Roman", "CMU Serif", "DejaVu Serif"], "mathtext.fontset": "cm",
                     "font.size": 9, "pdf.fonttype": 42, "text.color": "#191919", "axes.labelcolor": "#191919",
                     "xtick.color": "#666666", "ytick.color": "#666666", "axes.edgecolor": "#b0b0b0"})
BLUE, ORANGE, INK = "#257de0", "#f47230", "#191919"
rows = list(csv.DictReader(open("refinement.csv")))
col = lambda k: np.array([float(r[k]) for r in rows])
fig, (a, b) = plt.subplots(1, 2, figsize=(6.3, 2.75), constrained_layout=True)
n = col("cells")
a.loglog(n, col("phase4_bound"), color=ORANGE, lw=1.6, label="proved bound (Theorem 2)", zorder=2)
a.loglog(n, col("measured"), "o", color=BLUE, ms=5.5, mec="white", mew=0.8, label="measured", zorder=3)
a.set_xticks(n, [str(int(x)) for x in n]); a.minorticks_off()
a.set_xlabel("cells"); a.set_ylabel("largest error at time 1"); a.set_title("(a) Refining the grid", fontsize=9, loc="left")
a.legend(frameon=False, fontsize=8, loc="upper right")

N, K, D, L = 400, 223, 0.01, 6.0
h, dt = L/N, 1.0/K
m = np.arange(1, N); k = m*math.pi/L
z = 4*D*dt/h**2*np.sin(m*math.pi/(2*N))**2
exact = np.abs(np.exp(K*np.log(1 - z + z*z/2)) - np.exp(-D*k**2))
time_only = D*h**2*k**4/12 + D**2*h**2*k**6/12*dt + D**3*k**6/6*dt**2     # rate used for a finite sum, no decay
decay = (D*h**2*k**4/12 + D**3*k**6*dt**2/6)*np.minimum(1, 1/(D*k**2) + dt)
b.loglog(m, time_only, color="#666666", lw=1.2, ls=(0, (4, 2)), label="without decay")
b.loglog(m, decay, color=ORANGE, lw=1.6, label="Proposition 7")
b.loglog(m, exact, color=BLUE, lw=1.6, label="exact factor, used in Theorem 2")
b.set_ylim(1e-9, 1e6); b.minorticks_off()
b.set_xlabel("wave number $m$"); b.set_ylabel(r"bound on $|G_m-H_m|$"); b.set_title("(b) Method error of one wave", fontsize=9, loc="left")
b.legend(frameon=False, fontsize=8, loc="upper left")
for x in (a, b):
    x.spines[["top", "right"]].set_visible(False); x.grid(True, color="#e8e8e8", lw=0.6); x.set_axisbelow(True); x.tick_params(length=2)
fig.savefig("convergence.pdf", metadata={"Author": "codebydaksh", "Creator": None, "Producer": None, "CreationDate": None})
fig.savefig("/tmp/conv.png", dpi=170)
print(exact.max(), m[exact.argmax()], exact[0], decay.max(), time_only.max())
