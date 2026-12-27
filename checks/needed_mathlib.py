"""Lists the Mathlib files that a proof file needs, so that only those (and what they import) have to be downloaded.
Usage, from the root of the repository, after Lake has fetched the packages:   python3 checks/needed_mathlib.py EveryLate"""
import re, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
where = {}
for folder in sorted(root.glob("phase*")):
    for f in folder.glob("*.lean"):
        if f.stem == "lakefile": continue
        if f.stem in where: sys.exit(f"two files with the name {f.stem}")
        where[f.stem] = f
for base in (root / "rc2/lean", root / "rc2/lean/.lake/packages/floatlib"):
    for f in base.rglob("*.lean"):
        rel = f.relative_to(base)
        if ".lake" not in rel.parts: where.setdefault(".".join(rel.with_suffix("").parts), f)

def imports(path):
    """The imports at the top of a Lean file."""
    text = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", path.read_text(encoding="utf8"), flags=re.S))
    for line in text.splitlines():
        words = line.split()
        if not words or words == ["module"]: continue
        if "import" not in words[:3]: return
        yield words[-1]

seen, outside, todo = set(), set(), list(sys.argv[1:]) or sys.exit(__doc__)
while todo:
    m = todo.pop()
    if m in seen: continue
    seen.add(m)
    if m not in where: sys.exit(f"no file for {m}")
    for i in imports(where[m]):
        if i.split(".")[0] == "Mathlib": outside.add(i)
        elif i.split(".")[0] in ("Lean", "Std", "Init", "Batteries", "Aesop", "Qq"): pass
        else: todo.append(i)
print("\n".join(sorted(outside)))
print(f"{len(seen)} proof files need {len(outside)} Mathlib files directly", file=sys.stderr)
