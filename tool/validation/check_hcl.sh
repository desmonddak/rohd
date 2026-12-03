#!/usr/bin/env bash
# Copyright (C) 2026 Intel Corporation
# SPDX-License-Identifier: BSD-3-Clause
#
# check_hcl.sh
# Validate publication and HCL proofs against isolated, content-pinned sources.
#
# 2026 December 3
# Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

set -euo pipefail

if [[ $# != 1 || ! -d "$1" ]]; then
  echo "Usage: bash tool/validation/check_hcl.sh /path/to/rohd-hcl" >&2
  exit 2
fi

readonly REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
readonly HCL_ROOT="$(cd "$1" && pwd)"
readonly SCRATCH="$(mktemp -d)"
trap 'rm -rf "$SCRATCH"' EXIT

# A private index includes branch work without changing either checkout's index.
snapshot() (
  cd "$1"
  export GIT_INDEX_FILE="$SCRATCH/$2.index"
  git read-tree HEAD
  git add -A -- .
  git update-index --force-remove -- pubspec_overrides.yaml pubspec.lock
  tree="$(git write-tree)"
  echo "$2 source tree: $tree"
  mkdir "$SCRATCH/$2"
  git archive "$tree" | tar -x -C "$SCRATCH/$2"
)

snapshot "$REPO_ROOT" rohd
snapshot "$HCL_ROOT" hcl
if [[ -e "$SCRATCH/rohd/pubspec_overrides.yaml" ||
      -e "$SCRATCH/hcl/pubspec_overrides.yaml" ]]; then
  echo 'Acceptance snapshots must not contain checkout-only Pub overrides.' >&2
  exit 1
fi

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export ROHD_REQUIRE_LEAN=1
export ROHD_PREFER_PROOF=1
export ROHD_LEAN_WORKERS="${ROHD_LEAN_WORKERS:-2}"

cd "$SCRATCH/rohd"
dart pub publish --dry-run
bash tool/validation/install_lean.sh

cd "$SCRATCH/hcl"
dart pub add --offline "override:rohd:{\"path\":\"$SCRATCH/rohd\"}"
dart test test/formal --concurrency=2 --reporter=failures-only --no-retry
