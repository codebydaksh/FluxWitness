"""Checks an axiom audit by name. Usage: python3 checks/axioms.py AuditFile.lean log.txt      or: python3 checks/axioms.py --self-test
Every theorem listed with `#print axioms` must appear exactly once in the log, with no axiom outside the three standard ones."""
import re, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def problems(audit, log):
    want = re.findall(r"^#print axioms (\S+)", audit, re.M)
    got = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        got.setdefault(name, []).append({a.strip() for a in axioms.split(",")})
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log): got.setdefault(name, []).append(set())
    out = [f"no theorem listed"] if not want else []
    out += [f"listed twice: {n}" for n in sorted({n for n in want if want.count(n) > 1})]
    for n in want:
        if len(got.get(n, [])) != 1: out.append(f"{n}: found {len(got.get(n, []))} times in the log")
        elif got[n][0] - ALLOWED: out.append(f"{n}: uses {sorted(got[n][0] - ALLOWED)}")
    out += [f"not expected: {n}" for n in got if n not in want]
    if re.search(r"\berror\b:", log): out.append("the log contains an error")
    return want, out

if sys.argv[1:] == ["--self-test"]:
    audit = "#print axioms A.x\n#print axioms A.y\n"
    ok = "'A.x' depends on axioms: [propext,\n Quot.sound]\n'A.y' does not depend on any axioms\n"
    bad = [ok.replace("Quot.sound", "sorryAx"), ok.replace("A.y", "A.z"), ok + ok, "", ok + "f.lean:1:0: error: no\n"]
    if problems(audit, ok)[1]: sys.exit("self-test: a good log was refused")
    for b in bad:
        if not problems(audit, b)[1]: sys.exit("self-test: a bad log was accepted")
    print("self-test passed: 1 good log accepted, 5 bad logs refused")
else:
    want, out = problems(open(sys.argv[1], encoding="utf8").read(), open(sys.argv[2], encoding="utf8").read())
    if out: sys.exit("\n".join(["AXIOM AUDIT FAILED"] + out))
    print(f"axiom audit: {len(want)} theorems, each found once, standard axioms only")
