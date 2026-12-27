# The complete paper on the sign of the leapfrog scheme

`leapfrog-sign.pdf`, 12 pages, by codebydaksh. Draft for review, not peer reviewed. It contains every result on the sign with a full proof, and says for each one whether Lean has
checked it or not. It replaces the shorter texts: the technical note on the classification and `wave-preprint/`.

| File | Content |
|---|---|
| `leapfrog-sign.pdf`, `leapfrog-sign.tex` | The paper |
| `checks.py` | Tests every numbered result against the scheme itself, in about 20 seconds. Needs Python 3.9 or newer and numpy |
| `figures.py` | Draws the two figures. Needs matplotlib as well |

```
python checks.py
```

A test can only find mistakes. The proofs that Lean has checked are in [phase9b](../phase9b/README.md), [phase9c](../phase9c/README.md) and [phase10](../phase10/README.md). Their short test is `bash phase10/fast_check.sh`.
