#!/usr/bin/env python3
"""A001: independent exact-rational mutation audit of frozen heat benchmark.

Run: python3 research/a001/run_audit.py --source rc2/c/heat_1d_v2.c --output a001-output/gcc --compiler gcc
The frozen source is read, never overwritten. All mutants are generated in --output.
"""
import argparse
import difflib
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess

FROZEN_SOURCE_SHA = "193b7cca59ec2c5a6122d8da3580dafe4f7b298ebf65929ece610ac2df3d5405"
MUTATIONS = {
    "boundary_left_neighbor": (
        "int im1 = (i == 0)     ? 0     : i - 1;",
        "int im1 = (i == 0)     ? 1     : i - 1;",
    ),
    "heun_second_stage_sign": (
        "double tmp = U1[i] + dt * L[i];",
        "double tmp = U1[i] - dt * L[i];",
    ),
    "kernel_diffusivity_scale": (
        "L[i] = D_DIFF * uxx;",
        "L[i] = (1.125 * D_DIFF) * uxx;",
    ),
}
PROBE = r'''#define HEAT_NO_MAIN
#include "heat_1d_v2.c"
int main(void) {
    const double dx = (X_RIGHT - X_LEFT) / NX;
    const double dx2 = dx * dx;
    const double dt_max = 0.4 * dx * dx / (2.0 * D_DIFF);
    const int N = (int)ceil(T_END / dt_max);
    const double dt = T_END / N;
    double *const buf = malloc(3 * (size_t)NX * sizeof(double));
    if (!buf) return 3;
    double *const u = buf, *const L = buf + NX, *const U1 = buf + 2 * (size_t)NX;
    printf("PARAM %d %a %a %a %a\n", N, dx, dx2, dt, D_DIFF);
    const double PI = 3.14159265358979323846;
    for (int i = 0; i < NX; i++) {
        const double x = X_LEFT + (i + 0.5) * dx;
        u[i] = 1.0 + 0.5 * cos(PI * (x + 3.0) / 6.0);
    }
    puts("BEGIN initial");
    for (int i = 0; i < NX; i++) printf("%a\n", u[i]);
    for (int k = 0; k < N; k++) {
        if (heat_step(u, L, U1, NX, dx, dt) != 0) return 4;
        if (k == 0) {
            puts("BEGIN step1");
            for (int i = 0; i < NX; i++) printf("%a\n", u[i]);
        }
    }
    puts("BEGIN final");
    for (int i = 0; i < NX; i++) printf("%a\n", u[i]);
    free(buf);
    return 0;
}
'''

def sha(data):
    return hashlib.sha256(data).hexdigest()

def exact_heun(initial, dt, dx2, D):
    n = len(initial)
    v = [Fraction.from_float(x) for x in initial]
    d, h, q = [Fraction.from_float(x) for x in (D, dt, dx2)]
    def stencil(a):
        return [d * ((a[i+1 if i+1<n else i] - 2*a[i] + a[i-1 if i else i]) / q)
                for i in range(n)]
    L1 = stencil(v)
    stage = [v[i] + h*L1[i] for i in range(n)]
    L2 = stencil(stage)
    return [Fraction(1,2)*v[i] + Fraction(1,2)*(stage[i] + h*L2[i]) for i in range(n)]

def parse(stdout):
    lines = stdout.splitlines()
    assert lines[0].startswith("PARAM "), "Missing stored-parameter snapshot"
    hdr = lines[0].split()
    N = int(hdr[1]); assert N == 223, f"Unexpected N {N}"
    vals = {"N":N, "dx":float.fromhex(hdr[2]), "dx2":float.fromhex(hdr[3]),
            "dt":float.fromhex(hdr[4]), "D":float.fromhex(hdr[5])}
    sections = {}
    pos = 1
    for section in ("initial", "step1", "final"):
        assert lines[pos] == f"BEGIN {section}", f"Invalid section {section}"
        section_values = lines[pos+1:pos+401]
        assert len(section_values) == 400
        sections[section] = [float.fromhex(s) for s in section_values]
        pos += 401
    assert pos == len(lines)
    return vals, sections

def call(argv, cwd, timeout=60):
    return subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=timeout)

def run_case(name, source, root, gcc):
    directory = root / "cases" / name
    directory.mkdir(parents=True, exist_ok=True)
    (directory/"heat_1d_v2.c").write_text(source, encoding="utf-8")
    (directory/"benchmark_probe.c").write_text(PROBE, encoding="utf-8")
    cmd = [gcc, "-std=c11", "-O0", "-ffp-contract=off", "-fno-fast-math",
           "-Wall", "-Wextra", "benchmark_probe.c", "-lm", "-o", "benchmark_probe"]
    comp = call(cmd, directory)
    (directory/"compile.stdout.log").write_text(comp.stdout)
    (directory/"compile.stderr.log").write_text(comp.stderr)
    (directory/"compile.command.txt").write_text(" ".join(cmd)+"\n")
    if comp.returncode:
        raise RuntimeError(f"{name}: compilation failed: {comp.stderr[:350]}")
    program = call([str((directory/"benchmark_probe").resolve())], directory)
    (directory/"run.stdout.log").write_text(program.stdout)
    (directory/"run.stderr.log").write_text(program.stderr)
    if program.returncode:
        raise RuntimeError(f"{name}: run returned {program.returncode}: {program.stderr[:350]}")
    params, cells = parse(program.stdout)
    return {"source_sha256":sha(source.encode()), "probe_sha256":sha(PROBE.encode()),
            "stdout_sha256":sha(program.stdout.encode()), "compile_exit":comp.returncode,
            "run_exit":program.returncode, "compile_command":" ".join(cmd)}, params, cells

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--source", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    ap.add_argument("--compiler", default="gcc")
    opts = ap.parse_args()
    base = opts.source.read_text(encoding="utf-8")
    assert sha(base.encode()) == FROZEN_SOURCE_SHA, "SOURCE HASH MISMATCH: refusing non-frozen source"
    root = opts.output.resolve(); root.mkdir(parents=True, exist_ok=True)
    compiler = call([opts.compiler, "--version"], root)
    report = {"test":"A001 adversarial specification mutation audit",
              "source_sha256":FROZEN_SOURCE_SHA,
              "compiler":compiler.stdout.splitlines()[0],
              "sampled_grid_cells":400, "step_count":223,
              "oracle":"exact-rational one-step Heun on stored binary64 inputs and parameters",
              "oracle_tolerance":2e-15, "mutation_detection_threshold":1e-11,
              "wp_status":"NOT RUN (Frama-C unavailable in this environment)",
              "lean_status":"NOT RUN (Lean unavailable in this environment)",
              "compiler_semantics_status":"NOT FORMALLY VERIFIED", "cases":{}}
    baseline_data, params0, baseline = run_case("baseline", base, root, opts.compiler)
    exact = exact_heun(baseline["initial"], params0["dt"], params0["dx2"], params0["D"])
    exact_abs = lambda a: [float(abs(Fraction.from_float(a[i])-exact[i])) for i in range(400)]
    base_error = max(exact_abs(baseline["step1"]))
    if base_error >= 2e-15: raise RuntimeError(f"Baseline oracle failed: {base_error}")
    reference = [1.0+0.5*math.exp(-params0["D"]*(math.pi/6)**2*(223*params0["dt"]))*
                 math.cos(math.pi*(i+0.5)/400.0) for i in range(400)]
    ref_peak = max(abs(baseline["final"][i]-reference[i]) for i in range(400))
    report["params_hex"] = {k:float.hex(v) for k,v in params0.items() if k!="N"}
    report["baseline_one_step_exact_oracle_peak"] = base_error
    report["baseline_final_analytic_peak_double_eval"] = ref_peak
    report["baseline_model_PDE_threshold"] = 7.05e-9
    report["baseline_within_model_PDE_bound_observed"] = ref_peak <= 7.05e-9
    report["cases"]["baseline"] = {**baseline_data,
        "oracle_one_step_max_abs":base_error, "passes_one_step_oracle":True,
        "final_analytic_error_max_abs":ref_peak}
    for name,(old,new) in MUTATIONS.items():
        assert base.count(old)==1, (name, "mutation site not unique")
        mutant = base.replace(old,new,1)
        patch = "".join(difflib.unified_diff(base.splitlines(True),mutant.splitlines(True),
            fromfile="a/rc2/c/heat_1d_v2.c",tofile="b/rc2/c/heat_1d_v2.c"))
        (root/"patches").mkdir(exist_ok=True)
        (root/"patches"/f"{name}.patch").write_text(patch,encoding="utf-8")
        mdata,parameters,cells = run_case(name,mutant,root,opts.compiler)
        assert parameters==params0, f"Mutant {name} changed benchmark parameters"
        assert cells["initial"]==baseline["initial"], f"Mutant {name} changed initial grid"
        o = max(exact_abs(cells["step1"]))
        final_diff = max(abs(cells["final"][i]-baseline["final"][i]) for i in range(400))
        analytic = max(abs(cells["final"][i]-reference[i]) for i in range(400))
        report["cases"][name] = {**mdata,"patch_sha256":sha(patch.encode()),
            "oracle_one_step_max_abs":o,"passes_one_step_oracle":o<=2e-15,
            "first_step_detected":o>1e-11,"final_vs_baseline_max_abs":final_diff,
            "final_analytic_error_max_abs":analytic,
            "original_source_hash_guard":"REJECTS mutated source",
            "original_lean_theorem":"NOT RE-RUN: not connected to changed C source",
            "WP_replay":"NOT RUN"}
    report["summary"] = {"mutants":len(MUTATIONS),
        "numerically_detected":sum(report["cases"][name]["first_step_detected"] for name in MUTATIONS),
        "mutants_bypassing_numerical_oracle":sum(not report["cases"][name]["first_step_detected"] for name in MUTATIONS),
        "mutants_bypassing_WP":"UNKNOWN (not executed)",
        "specification_adequacy_proven":False}
    (root/"results.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    (root/"commands.txt").write_text("python3 research/a001/run_audit.py --source rc2/c/heat_1d_v2.c --output a001-output --compiler "+opts.compiler+"\n")
    print(json.dumps({k:v for k,v in report.items() if k not in ("cases","params_hex")},indent=2))
    for name,v in report["cases"].items():
        print(f"{name}: step1_error={v['oracle_one_step_max_abs']:.9e} passes={v['passes_one_step_oracle']} final_vs_analytic={v['final_analytic_error_max_abs']:.9e}")

if __name__ == "__main__":
    main()
