#!/usr/bin/env bash
# Run every gate: lint, format, types, unit tests, the Python certificate, the Lean build.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"

# Use the same development group as CI. Keep Python tools in one environment.
python -m ruff check .
python -m ruff format --check .
python -m mypy
if command -v prettier >/dev/null && [[ "$(prettier --version)" == "3.8.1" ]]; then
  prettier --check "**/*.md"
else
  npx --yes prettier@3.8.1 --check "**/*.md"
fi
python -m pytest -q tests
python -m universe >/dev/null
lake build --wfail
lake env lean Audit.lean
# The bridge: Lean reprints points.txt; tests/test_points.py compares Python with it.
lake exe points | diff - points.txt
# The same for positivity: Lean reprints its verdicts; tests/test_psd_cases.py runs Python on them.
lake exe psdcases | diff - psd-cases.txt
echo "ok"
