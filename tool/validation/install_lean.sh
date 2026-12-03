#!/usr/bin/env bash
# Copyright (C) 2026 Intel Corporation
# SPDX-License-Identifier: BSD-3-Clause
#
# install_lean.sh
# Install the pinned Lean toolchain and build ROHD's proof library locally or in CI.
#
# 2026 December 3
# Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

set -euo pipefail

if [[ $# != 0 ]]; then
  echo "Usage: bash tool/validation/install_lean.sh" >&2
  exit 2
fi

readonly REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
export PATH="$ELAN_HOME/bin:$PATH"

if ! command -v elan >/dev/null 2>&1; then
  installer="$(mktemp)"
  trap 'rm -f "$installer"' EXIT
  curl --fail --silent --show-error --location \
    https://elan.lean-lang.org/elan-init.sh --output "$installer"
  sh "$installer" -y --no-modify-path --default-toolchain none
fi

if [[ -n "${GITHUB_PATH:-}" ]]; then
  printf '%s\n' "$ELAN_HOME/bin" >> "$GITHUB_PATH"
fi

cd "$REPO_ROOT/lean"
lean --version
lake build
echo "Lean is ready. For subsequent shells: export PATH=\"$ELAN_HOME/bin:\$PATH\""
