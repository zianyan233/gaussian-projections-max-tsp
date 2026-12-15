#!/usr/bin/env bash
set -euo pipefail
lock=/tmp/math-sprint-lean-build.lock
until mkdir "$lock" 2>/dev/null; do sleep 0.5; done
trap 'rmdir "$lock"' EXIT
"$@"
