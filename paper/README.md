# Paper draft

`fluxwitness.pdf` is built from `fluxwitness.tex`. The table comes from `phase4/measure_series.py`, the figure
from `refinement.py` and `figure.py`.

```
python refinement.py
python figure.py
latexmk -pdf fluxwitness.tex
```

`refinement.py` needs only Python and the `rungiven` program (see `phase4/README.md`). `figure.py` needs numpy and
matplotlib, with LaTeX fonts optional.
