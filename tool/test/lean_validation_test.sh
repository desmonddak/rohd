#!/usr/bin/env bash
# Copyright (C) 2026 Intel Corporation
# SPDX-License-Identifier: BSD-3-Clause
#
# lean_validation_test.sh
# Exercise local/CI Lean entrypoints with isolated tools and failure injection.
#
# 2026 December 3
# Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

set -euo pipefail

readonly REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
readonly FIXTURE="$(mktemp -d)"
trap 'rm -rf "$FIXTURE"' EXIT
export ELAN_HOME="$FIXTURE/elan"
export CHECK_LOG="$FIXTURE/commands"
export GITHUB_PATH="$FIXTURE/github-path"
mkdir -p "$FIXTURE/tool/validation" "$FIXTURE/lean" "$ELAN_HOME/bin"
cp "$REPO_ROOT/tool/validation/"{install_lean,run_lean}.sh "$FIXTURE/tool/validation/"
for tool in elan lean lake dart; do
  cat > "$ELAN_HOME/bin/$tool" <<'STUB'
#!/usr/bin/env bash
set -euo pipefail
tool="${0##*/}"
printf '%s|%s|%s|%s|%s|%s\n' "$tool" "$*" "$PWD" \
  "${ROHD_REQUIRE_LEAN:-}" "${ROHD_PREFER_PROOF:-}" "${ROHD_LEAN_AUDIT:-}" >> "$CHECK_LOG"
if [[ "$tool" == "${FAIL_TOOL:-}" ]]; then exit 71; fi
STUB
  chmod +x "$ELAN_HOME/bin/$tool"
done

bash "$FIXTURE/tool/validation/install_lean.sh"
grep -Fq "lake|build|$FIXTURE/lean" "$CHECK_LOG"
[[ "$(cat "$GITHUB_PATH")" == "$ELAN_HOME/bin" ]]

mv "$ELAN_HOME/bin/elan" "$FIXTURE/elan-stub"
cat > "$ELAN_HOME/bin/curl" <<'STUB'
#!/usr/bin/env bash
set -euo pipefail
while [[ "$1" != --output ]]; do shift; done
printf '%s\n' '#!/bin/sh' 'cp "$ELAN_STUB" "$ELAN_HOME/bin/elan"' > "$2"
STUB
chmod +x "$ELAN_HOME/bin/curl"
ELAN_STUB="$FIXTURE/elan-stub" PATH="$ELAN_HOME/bin:/usr/bin:/bin" \
  bash "$FIXTURE/tool/validation/install_lean.sh"
[[ -x "$ELAN_HOME/bin/elan" ]]

for mode in test record check audit; do
  : > "$CHECK_LOG"
  bash "$FIXTURE/tool/validation/run_lean.sh" "$mode" --concurrency=2
  grep -Fq "lake|build|$FIXTURE/lean" "$CHECK_LOG"
  case "$mode" in
    test) expected='test test/formal --reporter=failures-only --no-retry --concurrency=2' ;;
    record) expected='run tool/validation/record_proofs.dart -- --concurrency=2' ;;
    check) expected='run tool/validation/record_proofs.dart --check -- --concurrency=2' ;;
    audit) expected='test test/formal/lean_audit_test.dart --reporter=failures-only --no-retry --concurrency=2' ;;
  esac
  grep -Fq "dart|$expected|$FIXTURE|1|1|" "$CHECK_LOG"
  if [[ "$mode" == audit ]]; then grep -Fq '|1|1|1' "$CHECK_LOG"; fi
done

for tool in lake dart; do
  status=0
  FAIL_TOOL="$tool" bash "$FIXTURE/tool/validation/run_lean.sh" check || status=$?
  [[ "$status" == 71 ]]
done
status=0
bash "$FIXTURE/tool/validation/run_lean.sh" invalid || status=$?
[[ "$status" == 2 ]]
status=0
bash "$FIXTURE/tool/validation/install_lean.sh" invalid || status=$?
[[ "$status" == 2 ]]
grep -Fq -- '- formal-validation' "$REPO_ROOT/.github/workflows/general.yml"
grep -Fq 'FORMAL_RESULT: ${{ needs.formal-validation.result }}' \
  "$REPO_ROOT/.github/workflows/general.yml"
grep -Fq 'run: bash tool/validation/install_lean.sh' "$REPO_ROOT/.github/workflows/general.yml"
grep -Fq 'run: bash tool/validation/run_lean.sh check' "$REPO_ROOT/.github/workflows/general.yml"
grep -Fq 'run: bash tool/validation/run_lean.sh audit' "$REPO_ROOT/.github/workflows/general.yml"
echo 'Lean validation entrypoint checks passed.'
