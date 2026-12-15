#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
./locked.sh lake build 2>&1 | tee "$log"
python3 - "$log" <<'PY'
from pathlib import Path
import re
import sys

source = Path("TourBound.lean").read_text()
if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source):
    raise SystemExit("unexpected proof placeholder or trust extension")
log = Path(sys.argv[1]).read_text()
expected = {"orient", "stability", "split_loss", "prepare", "join_step",
            "path_bound", "projection_core"}
reports = re.findall(r"'TourBound\.(\w+)' depends on axioms: \[([^\]]*)\]", log)
if {name for name, _ in reports} != expected:
    raise SystemExit("missing or unexpected #print axioms report")
for name, body in reports:
    if set(map(str.strip, body.split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"unexpected dependencies of {name}")
if re.search(r"/(home|Users)/|\berror:", log):
    raise SystemExit("check the log before saving")
print(f"PASS: {len(expected)} axiom reports")
PY
cp "$log" build.log
