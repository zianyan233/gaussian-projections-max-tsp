#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
log="$work/axioms.log"
lake env bash -s -- "$work" <<'LEAN_BUILD' | tee "$log"
set -euo pipefail
export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
lean -j1 -DwarningAsError=true -o "$1/TourKernel.olean" TourKernel.lean
lean -j1 -DwarningAsError=true -o "$1/TourBound.olean" TourBound.lean
lean -j1 -DwarningAsError=true Probe.lean
LEAN_BUILD
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path
expected = {"TourBound." + n for n in (
    "orient", "stability", "split_loss", "prepare", "join_step",
    "path_bound", "projection_core")}
names = re.findall(r"^#print axioms (\S+)$", Path("Probe.lean").read_text(), re.M)
assert len(names) == len(expected) and set(names) == expected
for fn in ("TourKernel.lean", "TourBound.lean", "Probe.lean"):
    src = Path(fn).read_text()
    if re.search(r"\b(sorry|admit|native_decide|implemented_by|unsafe|run_tac)\b|^\s*axiom\b", src, re.M):
        raise SystemExit(f"unexpected proof placeholder or trust extension in {fn}")
raw = Path(sys.argv[1]).read_text()
reports = [(k, {v.strip() for v in a.split(",") if v.strip()})
           for k, a in re.findall(r"^'(.*?)' depends on axioms: \[([^\]]*)\]$", raw, re.M)]
reports.extend((k, set()) for k in re.findall(r"^'(.*?)' does not depend on any axioms$", raw, re.M))
assert len(reports) == len(expected) and {k for k, _ in reports} == expected
assert all(a <= {"propext", "Classical.choice", "Quot.sound"} for _, a in reports)
print(f"PASS: {len(reports)} declarations; standard axioms only")
PY
