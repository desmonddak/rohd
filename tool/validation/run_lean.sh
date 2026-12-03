#!/usr/bin/env bash
# Copyright (C) 2026 Intel Corporation
# SPDX-License-Identifier: BSD-3-Clause
#
# run_lean.sh
# Run required Lean checks, proof-record maintenance or independent auditing.
#
# 2026 December 3
# Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

set -euo pipefail

usage() {
  echo "Usage: bash tool/validation/run_lean.sh [test|record|check|audit] [DART_TEST_ARGUMENT ...]"
}

mode="${1:-test}"
if [[ $# -gt 0 ]]; then shift; fi
case "$mode" in
  test|record|check|audit) ;;
  -h|--help) usage; exit 0 ;;
  *) usage >&2; exit 2 ;;
esac

readonly REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
for required in dart lake lean; do
  if ! command -v "$required" >/dev/null 2>&1; then
    echo "Missing $required. Install Dart and run bash tool/validation/install_lean.sh." >&2
    exit 1
  fi
done

export ROHD_REQUIRE_LEAN=1
export ROHD_PREFER_PROOF=1
export ROHD_LEAN_WORKERS="${ROHD_LEAN_WORKERS:-2}"
cd "$REPO_ROOT/lean"
lake build
cd "$REPO_ROOT"

case "$mode" in
  test)
    exec dart test test/formal --reporter=failures-only --no-retry "$@"
    ;;
  record)
    exec dart run tool/validation/record_proofs.dart -- "$@"
    ;;
  check)
    exec dart run tool/validation/record_proofs.dart --check -- "$@"
    ;;
  audit)
    export ROHD_LEAN_AUDIT=1
    exec dart test test/formal/lean_audit_test.dart --reporter=failures-only --no-retry "$@"
    ;;
esac
