# FluxWitness

FluxWitness studies numerical solutions of the heat and wave equations. It combines Lean 4 proofs of error bounds and wave positivity with numerical experiments and verification evidence for a C heat solver.

[![At step 40 the two-dimensional impulse response has zero negative sites at the CFL limit and 161 below it.](figures/wave-response.png)](#figures)

On an infinite square grid, a smaller timestep can change the sign of the wave response. Both examples satisfy the stability condition. [See the 2D classification and heat results](#figures).

## Publications

### Heat solver

[![Heat solver DOI 10.5281/zenodo.25657098](https://zenodo.org/badge/DOI/10.5281/zenodo.25657098.svg)](https://doi.org/10.5281/zenodo.25657098)

[A floating-point heat equation solver with a machine-checked total error bound in Lean 4](https://doi.org/10.5281/zenodo.25657098)

codebydaksh · Preprint · 2026 · [Heat proofs](phase8/)

### Wave classification

[![Wave classification DOI 10.5281/zenodo.25677952](https://zenodo.org/badge/DOI/10.5281/zenodo.25677952.svg)](https://doi.org/10.5281/zenodo.25677952)

[When is the leapfrog wave response never negative? A classification proved in Lean 4](https://doi.org/10.5281/zenodo.25677952)

codebydaksh · Technical note · 2026 · [Lean classification](phase9c/Classification.lean)

### Sign changes and norm bounds

[![Sign changes and norm bounds DOI 10.5281/zenodo.25678057](https://zenodo.org/badge/DOI/10.5281/zenodo.25678057.svg)](https://doi.org/10.5281/zenodo.25678057)

[Sign changes and sharp norm bounds for the leapfrog wave equation](https://doi.org/10.5281/zenodo.25678057)

codebydaksh · Preprint · 2026 · [PDF and LaTeX](wave-preprint/)

The Lean classification establishes when the impulse response stays nonnegative and when negative values occur at arbitrarily late steps. The stronger results on every sufficiently late step, the number of negative sites and norm growth have analytic proofs only.

To cite the software, use [CITATION.cff](CITATION.cff). To cite a result, use the corresponding DOI above.

## Results by phase

**Frozen RC2 result (2026-11-08).** For the rounded 400-cell model with 223 stored-timestep Heun updates, the pointwise final error against the effective-diffusivity cosine reference is bounded by **7.05 × 10⁻⁹**, provided the initial pointwise error is at most **2.4854 × 10⁻¹⁶**. The reference is evaluated at 223 times the stored timestep. This is **not** an unconditional theorem about arbitrary compiled executables.

An exact-rational checker certified the initial-error premise for 400 initial values from one instrumented C run. That run exhibited a peak final difference of about **7.027 × 10⁻⁹** from the numerically evaluated cosine reference. A separate comparison of C arithmetic against exact-real Heun arithmetic found **1.7243 × 10⁻¹⁵** maximum discrepancy after 223 steps, against the rounded model's accumulated budget **6.0433 × 10⁻¹³**. Measurements and formal claims have different scopes.

**Phase 2 result.** The solver is also written in Lean, and the bound is proved for that program with no hypotheses: running `solve` on the 400 stored starting values gives finite numbers within **7.05 × 10⁻⁹** of the exact solution at time 1. The proof uses only the standard axioms. See [phase2/README.md](phase2/README.md) for what is proved, measured and trusted. The C result above keeps its own conditions.

**Phase 9c result.** The complete answer to a question about the standard wave scheme, in **every number of dimensions**: when is its response to one push, on an infinite grid, never negative? In the CFL range, exactly when at most one direction is active, or exactly two are and the timestep is the largest one. In every other case it turns negative at infinitely many times. We found no earlier statement of the negative half. See [phase9c/README.md](phase9c/README.md).

**Phase 9b result.** The wave equation in **two dimensions**. On an infinite grid, at the largest stable timestep, the usual five-point scheme never answers a push with a negative value: every value is a square times a positive number. Just below that timestep this fails, and in three or more dimensions it fails also at the largest timestep, in both cases for every ratio of the directions. It gives a total error theorem, in the largest error over all points, for a floating-point solver. The positive half was known: it is the creation rate of random domino tilings of the Aztec diamond. See [phase9b/README.md](phase9b/README.md).

**Phase 9 result.** The wave equation: total error of a floating-point solver for a vibrating string, second order, in the largest error over all points. It rests on a machine-checked proof that, on an infinite line, the scheme never answers a push with a negative value. That fact was known, but the earlier Coq verification of this scheme had to leave it as an axiom. See [phase9/README.md](phase9/README.md).

**Phase 8 result.** The exact solution of the heat problem is **unique**, so the error theorems hold for any classical solution. And the solver is **second order** at every fixed time, for every twice continuously differentiable starting profile, with an explicit constant. See [phase8/README.md](phase8/README.md).

**Phase 7 result.** A rounding calculator: Lean reads a formula from a program and computes a proved bound for its rounding error. With it, total error theorems for three more solvers: diffusion, transport and cooling with variable coefficients, heat in two dimensions, and Burgers' equation while its solution is smooth. See [phase7/README.md](phase7/README.md).

**Phase 6 result.** One total error theorem that does not depend on the equation, used on a second equation: a solver for the transport equation, with its total error proved for every smooth periodic profile. See [phase6/README.md](phase6/README.md).

**Phase 5 result.** Explicit error rates for the program, and a proof that the scheme **converges** in exact arithmetic for every twice continuously differentiable starting profile, uniformly in time. See [phase5/README.md](phase5/README.md). All main theorems can be rechecked with a second proof checker: `bash checks/replay.sh`.

**Phase 4 result.** The error theorem now holds for **any twice continuously differentiable starting profile**, on any grid, with any stable timesteps. The method error of each wave is exact, so the bound is close to the measured error: within 8% in six of eight tests, and within a factor of two in the other two. One run with infinitely many waves is proved to within **2.13 × 10⁻⁶** with no hypotheses. See [phase4/README.md](phase4/README.md).

**Phase 3 result.** A theorem about the method, not one run: for any number of cells, any diffusivity, any stable timesteps and any finite sum of cosine waves, the program's distance to the exact solution is bounded by an explicit formula. Rounding contributes at most **13 K A / 2⁵³** after `K` steps, where `A` bounds the starting data. The Phase 2 result follows as a special case, and a second run with a four-term profile is proved to within **2.1 × 10⁻⁷** with no hypotheses. See [phase3/README.md](phase3/README.md).

## Figures

### Wave response on the infinite grid

The weights *a* and *b* are the squared Courant numbers along the two axes. In the [Lean classification](phase9c/Classification.lean), the response stays nonnegative on all three edges of the triangle. For each interior pair, some site is negative at infinitely many steps. The site can change with the step.

![The edges of the stable triangle give nonnegative responses. For a = b = ¼, the number of negative sites reaches 4,736 at step 199.](figures/wave-signs.png)

The maps and counts use exact integer arithmetic. Step 0 is a unit impulse at the origin with zero previous state. For equal weights 1/d, multiplying the response at step k by dᵏ preserves the signs and removes the denominators.

### Heat diffusion in the 400-cell C run

![The heat profile flattens. The peak final difference is about 7.027 × 10⁻⁹. The rounding discrepancy at step 223 is about 1.724 × 10⁻¹⁵.](figures/heat-run.png)

The middle plot compares the C output with the numerically evaluated cosine solution. The right plot isolates rounding by comparing with exact Heun arithmetic using the same stored parameters. The dashed lines show the rounded model’s bounds [under the RC2 assumptions](#results-by-phase).

<details>
<summary>Original heat figures at full size</summary>

![Heat profile and change from initialization](figures/heat-profile.png)

![Final per-cell error against PDE reference](figures/heat-error.png)

![C versus exact-real Heun arithmetic discrepancy](figures/heat-rounding-error.png)

</details>

## Project contents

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
| `checks/` | Independent proof checks: script and recorded log |
| `figures/` | Wave maps, sign counts, heat summary and original publication figures |
| `publication-source/` | Figure generation script and source publication materials |
| `supplements/rounding/` | Arithmetic-comparison harness, data, and figure |
| `supplements/wider-initialization/` | Post-RC2 wider initial-error theorem and certificates |
| `supplements/nominal-reference/` | Post-RC2 nominal-diffusivity reference results |
| `paper/` | Heat equation paper draft, figure and scripts |
| `wave-preprint/` | Wave preprint and LaTeX source |
| `LICENSE` | Apache License 2.0 |
| `THIRD_PARTY_NOTICES.md` | Files and proofs from other projects, with their licences |
| `docs/` | Scope, evidence provenance, release checksums and audit notes |
| `release-assets/` | Public-distribution ZIPs, not byte-identical to the private original RC2 archive |

The **post-RC2** wider-premise theorem permits an initial error up to **10⁻¹⁵** while retaining the **7.05 × 10⁻⁹** model bound. Wider driver/reference theorems are separately recorded. The four tested glibc/musl builds satisfy the *original* RC2 initial-error premise. See [the post-RC2 results](docs/POST_RC2_RESULTS.md) for scope and limitations.

## Reproduce and review

Start with [RC2 reproduction instructions](rc2/README.md) and the [replay audit](docs/REPLAY_LOG_NOTE.md). On a fresh machine with Lean 4.35, Lake and pinned upstream dependencies, the proposed test is `lake build ReleaseAudit` from `rc2/lean/`. A fully clean upstream-dependency build has not yet been independently demonstrated. Historical local replay and Frama-C/WP evidence are archived, but the compiler, runtime, memory layout, initialization and cross-tool interpretation remain explicit trust boundaries.

## Integrity and distribution boundary

The original frozen RC2 ZIP is preserved **outside this public repository** with SHA-256:

`d55c547640122ca101adba48b4fccd4d70067c2978a2a4c96983a76e5079a1b0`

This repository is a **path-redacted public distribution**, not an identical byte-for-byte reproduction of the original archive. A few archived machine-path strings were replaced; no theorem statements or proof commands were rewritten. See [distribution provenance](docs/DISTRIBUTION_PROVENANCE.md) for the exact modified files. Each public-distribution ZIP has its own checksum and is distinct from the original frozen RC2 archive. The publication DOIs above identify the papers, not the frozen RC2 archive.

## Licence

Copyright 2026 codebydaksh. Licensed under the [Apache License 2.0](LICENSE). A few files belong to other projects and keep their own licences. They are listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
