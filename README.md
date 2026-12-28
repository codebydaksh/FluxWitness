# FluxWitness

[![At step 40 with both weights equal to one quarter, the wave has 161 negative sites. Red marks include samples hidden by nearer rows.](figures/research/impulse.png)](https://codebydaksh.github.io/FluxWitness/)

**[Run the interactive experiment ↗](https://codebydaksh.github.io/FluxWitness/)** · [Wave theorem](#the-wave-theorem) · [Heat results](#the-heat-solver) · [Verification](#verification) · [Publications](#publications)

FluxWitness uses Lean 4 to study two questions in numerical analysis. When does a wave on a grid preserve the sign of a single impulse? How far can a floating-point heat solver drift from the exact solution?

## A smaller timestep can change the sign

Give one site on an infinite square grid a unit impulse at step 0. Start the previous step at zero. With equal weights at the stability limit, the leapfrog response stays nonnegative. Reduce both weights from ½ to ¼ and the center drops to **−¼ at step 3**. Both choices satisfy the stability condition.

<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="figures/research/first.png">
  <img alt="Steps 0 through 12. At step 3, the first red square appears at the center of the grid on the right. The left grid stays nonnegative." src="figures/research/steps.gif">
</picture>

Each dot or square represents one grid site. The animation uses exact integer arithmetic for the signs. [Pause and inspect individual steps](https://codebydaksh.github.io/FluxWitness/#experiment) or [view the still at step 3](figures/research/first.png).

## The wave theorem

Each direction has a fixed nonnegative weight $a_i=(c_i\,\Delta t/h_i)^2$. Let $S=\sum_i a_i\leq 1$ and count only directions with positive weight. The [Lean classification](phase9c/Classification.lean) covers the infinite grid in every finite dimension.

![One direction stays nonnegative. Two stay nonnegative exactly at the limit. With three or more active directions, negative values occur infinitely often throughout the stable range.](figures/research/matrix.svg)

With zero active directions the response also stays nonnegative. In the negative cases, **some site is negative at every step from some step on**, also [proved in Lean](phase10/). The site can vary. A string with fixed ends can reflect a pulse with reversed sign, so the infinite-grid conclusion does not transfer directly to that setting.

Why does the sign matter? When all kernel entries are nonnegative, their absolute values sum to their ordinary sum. This gives a direct bound on how much local rounding errors can accumulate. Once signs mix, cancellation can hide amplification.

[Complete paper with all proofs](wave-paper/leapfrog-sign.pdf) · [Earlier work and the classification proof](phase9c/) · [Two-dimensional solver](phase9b/) · [Fixed-end string](phase9/)

## The heat solver

**Frozen RC2 result (2026-11-08).** For the rounded 400-cell model with 223 stored-timestep Heun updates, the pointwise final error against the effective-diffusivity cosine reference is bounded by **7.05 × 10⁻⁹**, provided the initial pointwise error is at most **2.4854 × 10⁻¹⁶**. The reference is evaluated at 223 times the stored timestep. This is **not** an unconditional theorem about arbitrary compiled executables.

An exact-rational checker certified the initial-error premise for 400 initial values from one instrumented C run. That run exhibited a peak final difference of about **7.027 × 10⁻⁹** from the numerically evaluated cosine reference. A separate comparison of C arithmetic against exact-real Heun arithmetic found **1.7243 × 10⁻¹⁵** maximum discrepancy after 223 steps, against the rounded model's accumulated budget **6.0433 × 10⁻¹³**. Measurements and formal claims have different scopes.

![Profile change, total error against the effective-diffusivity reference and rounding discrepancy against exact Heun arithmetic. Dashed lines give the model bounds.](figures/research/charts.svg)

**Phase 2 result.** The solver is also written in Lean, and the bound is proved for that program with no hypotheses: running `solve` on the 400 stored starting values gives finite numbers within **7.05 × 10⁻⁹** of the exact solution at time 1. The proof uses only the standard axioms. See [phase2/README.md](phase2/README.md) for what is proved, measured and trusted. The C result above keeps its own conditions.

<details>
<summary>Original heat figures and data</summary>

![Heat profile and change from initialization](figures/heat-profile.png)

![Final per-cell error against PDE reference](figures/heat-error.png)

![C versus exact-real Heun arithmetic discrepancy](figures/heat-rounding-error.png)

[Captured C run](rc2/evidence/cosine-one-invocation-6asyt36h/) · [Rounding measurements](supplements/rounding/evidence/error_vs_k.csv)

</details>

## Verification

![The executable Lean solver appears in a theorem about the logical Float model. Lean replays proofs, and Nanoda independently checks selected exports.](figures/research/flow.svg)

The [replay script](checks/replay.sh) runs Lean’s checker and exports selected theorems with their dependencies for Nanoda. These checks cover proof terms. Compiled execution relies on the compiler, runtime and hardware. The [C evidence](rc2/evidence/) has its own assumptions.

## Publications

[A floating-point heat equation solver with a machine-checked total error bound in Lean 4](https://doi.org/10.5281/zenodo.25657098)

[![Heat solver DOI 10.5281/zenodo.25657098](https://zenodo.org/badge/DOI/10.5281/zenodo.25657098.svg)](https://doi.org/10.5281/zenodo.25657098) &nbsp; codebydaksh · Preprint · 2026 · [Heat proofs](phase8/)

[When is the leapfrog wave response never negative? A classification proved in Lean 4](https://doi.org/10.5281/zenodo.25677952)

[![Wave classification DOI 10.5281/zenodo.25677952](https://zenodo.org/badge/DOI/10.5281/zenodo.25677952.svg)](https://doi.org/10.5281/zenodo.25677952) &nbsp; codebydaksh · Technical note · 2026 · [Lean classification](phase9c/Classification.lean)

[Sign changes and sharp norm bounds for the leapfrog wave equation](https://doi.org/10.5281/zenodo.25678057)

[![Sign changes and norm bounds DOI 10.5281/zenodo.25678057](https://zenodo.org/badge/DOI/10.5281/zenodo.25678057.svg)](https://doi.org/10.5281/zenodo.25678057) &nbsp; codebydaksh · Preprint · 2026 · [PDF and LaTeX](wave-preprint/)

[When does the leapfrog wave scheme answer a push with a negative value?](wave-paper/leapfrog-sign.pdf) codebydaksh · Draft for review · 2026 · [Paper, source and tests](wave-paper/). This is the complete text on the sign of the wave scheme. It replaces the technical note and the wave preprint above and has no DOI yet.

Two results are proved in Lean: when the impulse response stays nonnegative, and that in every other case some site is negative at every sufficiently late step ([Phase 10](phase10/)). The results on the number of negative sites, fixed sites and norm growth have analytic proofs only.

To cite the software, use [CITATION.cff](CITATION.cff). To cite a result, use the corresponding DOI above.

## Results by phase

<details>
<summary>Waves · Phases 9, 9b, 9c and 10</summary>

**Phase 9 result.** The floating-point string solver has a total error bound in the maximum norm. The method error is second order. It rests on a machine-checked proof that, on an infinite line, the scheme never answers a push with a negative value. That fact was known, but the earlier Coq verification of this scheme had to leave it as an axiom. See [phase9/README.md](phase9/README.md).

**Phase 9b result.** The wave equation in **two dimensions**. On an infinite grid, at the largest stable timestep, the usual five-point scheme never answers a push with a negative value: every value is a square times a positive number. Just below that timestep this fails, and in three or more dimensions it fails also at the largest timestep, in both cases for every ratio of the directions. It gives a total error theorem, in the largest error over all points, for a floating-point solver. The positive half was known: it is the creation rate of random domino tilings of the Aztec diamond. See [phase9b/README.md](phase9b/README.md).

**Phase 9c result.** The complete answer to a question about the standard wave scheme, in **every number of dimensions**: when is its response to one push, on an infinite grid, never negative? In the CFL range, exactly when at most one direction is active, or exactly two are and the timestep is the largest one. In every other case it turns negative at infinitely many times. We found no earlier statement of the negative half. See [phase9c/README.md](phase9c/README.md).

**Phase 10 result.** In every one of those other cases the response has a negative value at **every late step**, not only at infinitely many. The proof is a new one and looks at one step at a time. See [phase10/README.md](phase10/README.md).

</details>

<details>
<summary>Heat, transport and rounding · Phases 2–8</summary>

**Phase 2 result.** The solver is also written in Lean, and the bound is proved for that program with no hypotheses: running `solve` on the 400 stored starting values gives finite numbers within **7.05 × 10⁻⁹** of the exact solution at time 1. The proof uses only the standard axioms. See [phase2/README.md](phase2/README.md) for what is proved, measured and trusted. The C result above keeps its own conditions.

**Phase 3 result.** A theorem about the method, not one run: for any number of cells, any diffusivity, any stable timesteps and any finite sum of cosine waves, the program's distance to the exact solution is bounded by an explicit formula. Rounding contributes at most **13 K A / 2⁵³** after `K` steps, where `A` bounds the starting data. The Phase 2 result follows as a special case, and a second run with a four-term profile is proved to within **2.1 × 10⁻⁷** with no hypotheses. See [phase3/README.md](phase3/README.md).

**Phase 4 result.** The error theorem now holds for **any twice continuously differentiable starting profile**, on any grid, with any stable timesteps. The method error of each wave is exact, so the bound is close to the measured error: within 8% in six of eight tests, and within a factor of two in the other two. One run with infinitely many waves is proved to within **2.13 × 10⁻⁶** with no hypotheses. See [phase4/README.md](phase4/README.md).

**Phase 5 result.** Explicit error rates for the program, and a proof that the scheme **converges** in exact arithmetic for every twice continuously differentiable starting profile, uniformly in time. See [phase5/README.md](phase5/README.md). All main theorems can be rechecked with a second proof checker: `bash checks/replay.sh`.

**Phase 6 result.** One total error theorem that does not depend on the equation, used on a second equation: a solver for the transport equation, with its total error proved for every smooth periodic profile. See [phase6/README.md](phase6/README.md).

**Phase 7 result.** A rounding calculator: Lean reads a formula from a program and computes a proved bound for its rounding error. With it, total error theorems for three more solvers: diffusion, transport and cooling with variable coefficients, heat in two dimensions, and Burgers' equation while its solution is smooth. See [phase7/README.md](phase7/README.md).

**Phase 8 result.** The exact solution of the heat problem is **unique**, so the error theorems hold for any classical solution. And the solver is **second order** at every fixed time, for every twice continuously differentiable starting profile, with an explicit constant. See [phase8/README.md](phase8/README.md).

</details>

## Project contents

<details>
<summary>Repository map and supplementary evidence</summary>

| Path | Content |
|---|---|
| `rc2/lean/` | Frozen RC2 Lean sources and six-declaration audit module |
| `rc2/c/` | Shipped C heat solver source |
| `rc2/evidence/` | Recorded execution, proof, and Frama-C/WP evidence |
| `rc2/README.md` | Detailed RC2 reproduction and trust statements |
| `phase2/` | The solver in Lean and its unconditional error theorem |
| `phase3/` | The error theorem for any grid and any finite sum of cosine waves |
| `phase4/` | The error theorem for any smooth starting profile |
| `phase5/` | Explicit rates, and convergence of the scheme |
| `phase6/` | The error theorem for any equation, and the transport equation |
| `phase7/` | The rounding calculator, and solvers for three more families of equations |
| `phase8/` | Heat equation: uniqueness of the solution, and second order at a fixed time |
| `phase9/` | The wave equation: a string with fixed ends |
| `phase9b/` | The wave equation in two dimensions, and a sharper bound for the string |
| `phase9c/` | The complete classification of nonnegative responses, in every dimension |
| `phase10/` | In all other cases: a negative value at every late step |
| `checks/` | Independent proof checks: script and recorded log |
| `figures/` | Research illustrations, animation and original heat figures |
| `publication-source/` | Figure generation script and source publication materials |
| `supplements/rounding/` | Arithmetic-comparison harness, data, and figure |
| `supplements/wider-initialization/` | Post-RC2 wider initial-error theorem and certificates |
| `supplements/nominal-reference/` | Post-RC2 nominal-diffusivity reference results |
| `paper/` | Heat equation paper draft, figure and scripts |
| `wave-paper/` | The complete paper on the sign of the wave scheme, with all proofs and a 20-second test |
| `wave-preprint/` | Earlier wave preprint and LaTeX source |
| `LICENSE` | Apache License 2.0 |
| `THIRD_PARTY_NOTICES.md` | Files and proofs from other projects, with their licences |
| `docs/` | Scope, evidence provenance, release checksums and audit notes |
| `release-assets/` | Public-distribution ZIPs, not byte-identical to the private original RC2 archive |

The **post-RC2** wider-premise theorem permits an initial error up to **10⁻¹⁵** while retaining the **7.05 × 10⁻⁹** model bound. Wider driver/reference theorems are separately recorded. The four tested glibc/musl builds satisfy the *original* RC2 initial-error premise. See [the post-RC2 results](docs/POST_RC2_RESULTS.md) for scope and limitations.

</details>

## Reproduce and review

Start with [RC2 reproduction instructions](rc2/README.md) and the [replay audit](docs/REPLAY_LOG_NOTE.md). On a fresh machine with Lean 4.35, Lake and pinned upstream dependencies, the test is `lake build ReleaseAudit` from `rc2/lean/`. [GitHub Actions](https://github.com/codebydaksh/FluxWitness/actions/workflows/clean-build.yml) runs it on a fresh machine for every push, together with all phases. It takes the compiled Mathlib from the official cache. A build that also compiles Mathlib from source, or a run by another person, has not been recorded. Historical local replay and Frama-C/WP evidence are archived, but the compiler, runtime, memory layout, initialization and cross-tool interpretation remain explicit trust boundaries.

## Integrity and distribution boundary

The original frozen RC2 ZIP is preserved **outside this public repository** with SHA-256:

`d55c547640122ca101adba48b4fccd4d70067c2978a2a4c96983a76e5079a1b0`

This repository is a **path-redacted public distribution**, not an identical byte-for-byte reproduction of the original archive. A few archived machine-path strings were replaced; no theorem statements or proof commands were rewritten. See [distribution provenance](docs/DISTRIBUTION_PROVENANCE.md) for the exact modified files. Each public-distribution ZIP has its own checksum and is distinct from the original frozen RC2 archive. The publication DOIs above identify the papers, not the frozen RC2 archive.

## Licence

Copyright 2026 codebydaksh. Licensed under the [Apache License 2.0](LICENSE). A few files belong to other projects and keep their own licences. They are listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
