"""Error of the Lean solver against the bounds as the grid is refined, for the profile (4 - 2 cos θ)/(5 - 4 cos θ).
Writes refinement.csv. Usage, from paper/:   python refinement.py   (needs rungiven, see phase4/README.md)"""
import math, sys
from pathlib import Path
here = Path(__file__).parent
sys.path.insert(0, str(here.parent / "phase4"))
from measure_series import F, bits, measure

rows = ["cells,steps,measured,phase4_bound,phase3_bound"]
for n in [25, 50, 100, 200, 400, 800]:
    c = [math.cos(math.pi * (i + 0.5) / n) for i in range(n)]
    K, e, b, old = measure(n, [(m, 0.5**m) for m in range(150)], 0.01, 6.0, 1.0, [bits((4 - 2*x) / (5 - 4*x)) for x in c], F(1, 2**149))
    rows.append(f"{n},{K},{e:.4e},{b:.4e},{old:.4e}")
    print(rows[-1], flush=True)
(here / "refinement.csv").write_text("\n".join(rows) + "\n")
