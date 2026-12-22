#!/usr/bin/env bash
# Verify one commit on this machine, with no CI service: every gate of check.sh on
# Python 3.11 and 3.14, then the Mathlib package descent/. Each stage runs in its own
# clean clone of the commit, so uncommitted files never count.
#
#   ./verify.sh [REV]             verify REV (default HEAD)
#   ./verify.sh --if-needed REV   do nothing if REV already has a passing report
#   ./verify.sh --install-hook    verify before every push from this clone
#
# Report: .verify/<sha>.md, with no dates or timings, so equal runs give equal bytes.
# Mathlib cache: $UNIVERSE_CACHE, default ~/.cache/universe.
set -euo pipefail

# Git sets GIT_DIR and friends inside hooks; they would redirect the clones below.
root=$(cd "$(dirname "$0")" && pwd)
# shellcheck disable=SC2046
unset $(git rev-parse --local-env-vars)
cd "$root"
export PATH="$HOME/.elan/bin:$PATH"
cache=${UNIVERSE_CACHE:-$HOME/.cache/universe}

if [[ "${1:-}" == --install-hook ]]; then
  current=$(git config core.hooksPath || true)
  if [[ -n "$current" && "$current" != .githooks ]]; then
    echo "core.hooksPath is already $current; not changed" >&2
    exit 1
  fi
  git config core.hooksPath .githooks
  echo "pre-push verification is on; undo with: git config --unset core.hooksPath"
  exit 0
fi

if_needed=false
if [[ "${1:-}" == --if-needed ]]; then
  if_needed=true
  shift
fi
sha=$(git rev-parse --verify "${1:-HEAD}^{commit}")
report="$root/.verify/$sha.md"
if $if_needed && [[ -f "$report" ]] && grep -qx "Result: PASS" "$report"; then
  echo "$sha already verified: $report"
  exit 0
fi
for tool in git uv lake lean; do
  command -v "$tool" >/dev/null || { echo "$tool is required" >&2; exit 1; }
done

logs="$root/.verify/$sha.logs"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
rm -rf "$logs" "$report"
mkdir -p "$logs" "$cache"

checkout() { # name
  git clone -q --shared --no-checkout "$root" "$work/$1"
  git -C "$work/$1" checkout -q --detach "$sha"
  cd "$work/$1"
}

python_stage() { # version
  checkout "py$1"
  ./check-pythons.sh "$1"
}

mathlib_stage() {
  checkout descent
  if [[ ! -f descent/lakefile.toml ]]; then
    echo "descent/ is not in this commit"
    return 0
  fi
  cmp lean-toolchain descent/lean-toolchain
  cd descent
  # One cache entry per toolchain, manifest and set of imported Mathlib modules.
  modules=$(grep -rhoE '^import Mathlib[A-Za-z0-9_.]*' Descent Descent.lean | awk '{print $2}' | sort -u)
  key=$( (cat lean-toolchain lake-manifest.json; echo "$modules") | git hash-object --stdin)
  entry="$cache/mathlib-$key"
  mkdir -p .lake
  if [[ ! -d "$entry" ]]; then
    echo "filling $entry"
    fresh=$(mktemp -d "$cache/tmp.XXXXXX")
    ln -s "$fresh" .lake/packages
    # shellcheck disable=SC2086
    if ! { MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get $modules; }; then
      rm -rf "$fresh"
      echo "Mathlib download failed: check the network and TLS certificates" >&2
      return 1
    fi
    rm .lake/packages
    mv "$fresh" "$entry" 2>/dev/null || rm -rf "$fresh"
  fi
  # Only sources and prebuilt Mathlib are reused; Universe and Descent build from zero.
  ln -s "$entry" .lake/packages
  python3 - lake-manifest.json <<'PY'
import json, subprocess, sys
for package in json.load(open(sys.argv[1]))["packages"]:
    if package["type"] == "git":
        path = ".lake/packages/" + package["name"]
        git = ["git", "-C", path]
        head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        if head != package["rev"] or subprocess.check_output([*git, "status", "--porcelain", "-uno"]):
            sys.exit(f"cached {package['name']} differs from the manifest")
PY
  lake build --wfail
  lake env lean Audit.lean
}

run() { # name command...
  local name=$1
  shift
  # A subshell with its own set -e: calling it in a condition would switch -e off.
  set +e
  ( set -e; "$@" ) >"$logs/$name.log" 2>&1
  echo $? >"$logs/$name.status"
  set -e
  echo "$name: exit $(cat "$logs/$name.status")"
}

echo "verifying $sha"
run python-3.11 python_stage 3.11 &
run python-3.14 python_stage 3.14 &
run mathlib mathlib_stage &
wait

result=PASS
rows=""
for name in python-3.11 python-3.14 mathlib; do
  status=$(cat "$logs/$name.status" 2>/dev/null || echo missing)
  outcome=pass
  if [[ "$status" != 0 ]]; then
    outcome="FAIL ($status)"
    result=FAIL
  fi
  facts=$(grep -oE '^Python [0-9.]+|[0-9]+ (passed|failed)|Audited [0-9]+ [A-Za-z]+ theorems|descent/ is not in this commit' \
    "$logs/$name.log" | paste -sd ';' - | sed 's/;/; /g' || true)
  rows+="| $name | $outcome | $facts |"$'\n'
done
{
  echo "# Verification of $sha"
  echo
  echo "Result: $result"
  echo
  echo "- Tree: $(git rev-parse "$sha^{tree}")"
  echo "- Toolchain: $(git show "$sha:lean-toolchain")"
  echo "- Platform: $(uname -sm)"
  echo
  echo "| Stage | Outcome | Facts |"
  echo "| ----- | ------- | ----- |"
  printf '%s' "$rows"
} >"$report"
cat "$report"
if [[ $result != PASS ]]; then
  for name in python-3.11 python-3.14 mathlib; do
    if [[ "$(cat "$logs/$name.status" 2>/dev/null)" != 0 ]]; then
      echo "--- $logs/$name.log"
      tail -n 25 "$logs/$name.log"
    fi
  done >&2
  exit 1
fi
