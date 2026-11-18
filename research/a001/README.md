# FluxWitness A001: numerical mutation audit

**Scope:** Three seeded C implementation mutations against the frozen 400-cell, 223-step RC2 benchmark. This work is isolated on `research/a001-mutation-audit`. Original source, RC2 release tags, and release assets are unchanged.

**Question:** Do deliberately wrong implementation changes produce numerical results that violate an independently evaluated Heun step?

## Reproduction

Requirements: Python 3.10+, an ordinary CPU and GCC or Clang. From the repository root:

```sh
python3 research/a001/run_audit.py --source rc2/c/heat_1d_v2.c --output a001-output/gcc --compiler gcc
python3 research/a001/run_audit.py --source rc2/c/heat_1d_v2.c --output a001-output/clang --compiler clang
```

The runner checks that the baseline C source has SHA-256 `193b7cca59ec2c5a6122d8da3580dafe4f7b298ebf65929ece610ac2df3d5405` before generating mutants. Every case is compiled using `-std=c11 -O0 -ffp-contract=off -fno-fast-math -Wall -Wextra`, linked with `-lm`. The probe emits each of the 400 initial, step-1 and final-step binary64 values in hexadecimal. The independent Python oracle uses `fractions.Fraction` to compute one exact-rational Heun step from those stored initial doubles and stored parameters.

| Implementation | Maximum one-step error vs rational oracle | Peak final error vs analytic cosine | Detection |
|---|---:|---:|---|
| Original frozen source | 1.896946e-16 | 7.027050e-9 | Baseline passes |
| Mutated left boundary | 4.921777e-6 | 1.156238e-4 | Detected |
| Mutated second Heun stage | 6.146834e-6 | 1.368882e-3 | Detected |
| Mutated diffusivity | 7.683536e-7 | 1.708397e-4 | Detected |

Baseline oracle tolerance: 2e-15. Mutation-detection threshold: 1e-11. Both values were fixed before executing the mutants. All 3 of 3 seeded numerical faults were detected. Local GCC 14.2 and Clang 17.0 tests produced identical numeric output hashes. Case hashes and measurements appear in `evidence/local-summary.json`; the full run generates exact patch files, compile commands, stdout/stderr logs and hex-value traces.

**What this does not establish:** Frama-C/WP, Lean and Rocq were **not rerun** against mutated C. The unchanged Lean theorem says nothing about arbitrary altered C. The original source-hash guard rejects all three mutants, but that is an integrity check, not a semantic specification-strength result. No successful formal-specification bypass was observed or tested.

**Next gate:** Freeze the original ACSL contracts and rerun the three mutants through the same Frama-C/WP acceptance checks used for RC2, recording exact goals and failures. An actual specification weakness requires independently confirmed incorrect behavior *and* acceptance by the relevant formal check. Do not expand the mutation set or claim end-to-end verification without that evidence.
