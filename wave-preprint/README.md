# Sign changes and sharp norm bounds for the leapfrog wave equation

**codebydaksh · Preprint v1.0 · 27 December 2026 · Not peer reviewed**

> A longer text with full proofs is in [`wave-paper/`](../wave-paper/README.md). Since this preprint, the result on every sufficiently late step has also been proved in Lean, see [`phase10/`](../phase10/README.md).

[Read the preprint](FluxWitness-wave-v1.pdf) · [LaTeX source](FluxWitness-wave-v1.tex) · [Pinned Lean classification](https://github.com/codebydaksh/FluxWitness/blob/5d8e6404cac0acec802427719c6894e1a92533f3/phase9c/Classification.lean)

The paper studies a single impulse on an infinite rectangular grid with fixed nonnegative weights whose sum is at most one.

- Theorem 1 is formalised in Lean. It classifies nonnegativity at all times and at all sufficiently late times.
- Theorems 2–4, 6 and 7, Lemma 5 and Corollary 8 use analytic arguments. The paper addresses negative sites at every sufficiently late step, recurrence at a fixed site, absolute mass growth and a quantitative lower bound on the number of negative sites in two dimensions.
- The analytic results await independent expert review. The preprint makes no claim of priority. GPT and Claude Opus contributed to the mathematics, code, proofs and writing.

Compile the source twice with pdfLaTeX. The formalisation and replay instructions are in the repository at the linked revision. The heat equation preprint has a [separate record](https://doi.org/10.5281/zenodo.25657098).
