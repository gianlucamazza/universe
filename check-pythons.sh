#!/usr/bin/env bash
# Run ./check.sh once per Python version of the CI matrix, each in a fresh
# environment with the development group. Use it when GitHub Actions cannot run.
set -euo pipefail
cd "$(dirname "$0")"
command -v uv >/dev/null || { echo "uv is required" >&2; exit 1; }

versions=("${@:-3.11 3.14}")
read -r -a versions <<<"${versions[*]}"
for version in "${versions[@]}"; do
  env_dir=$(mktemp -d)
  trap 'rm -rf "$env_dir"' EXIT
  echo "== Python $version"
  uv venv -q --python "$version" "$env_dir"
  uv pip install -q -p "$env_dir" -e . --group dev
  (
    # shellcheck disable=SC1091
    source "$env_dir/bin/activate"
    python --version
    ./check.sh
  )
  rm -rf "$env_dir"
  trap - EXIT
done
echo "ok: ${versions[*]}"
