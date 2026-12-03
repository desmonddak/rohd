#!/usr/bin/env bash
# Copyright (C) 2026 Intel Corporation
# SPDX-License-Identifier: BSD-3-Clause
#
# check_hcl_test.sh
# Check downstream snapshot isolation without running SDKs or changing worktrees.
#
# 2026 December 3
# Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

set -euo pipefail

readonly REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
readonly FIXTURE="$(mktemp -d)"
trap 'rm -rf "$FIXTURE"' EXIT
export CHECK_LOG="$FIXTURE/commands"
mkdir -p "$FIXTURE/rohd/tool/validation" "$FIXTURE/hcl" "$FIXTURE/bin"
cp "$REPO_ROOT/tool/validation/check_hcl.sh" "$FIXTURE/rohd/tool/validation/"
printf '%s\n' '#!/bin/bash' 'echo install >> "$CHECK_LOG"' \
  > "$FIXTURE/rohd/tool/validation/install_lean.sh"
for repo in rohd hcl; do
  git -C "$FIXTURE/$repo" init -q
  printf 'name: %s\n' "$repo" > "$FIXTURE/$repo/pubspec.yaml"
  echo 'checkout-only' > "$FIXTURE/$repo/pubspec_overrides.yaml"
  echo 'checkout-only' > "$FIXTURE/$repo/pubspec.lock"
  git -C "$FIXTURE/$repo" add .
  git -C "$FIXTURE/$repo" -c user.name=Fixture -c user.email=fixture@example.invalid \
    commit -qm $'Fixture\n\nCo-authored-by: Copilot <223556219+Copilot@users.noreply.github.com>'
  echo 'uncommitted source' > "$FIXTURE/$repo/new-source"
done
before_rohd="$(git -C "$FIXTURE/rohd" write-tree)"
before_hcl="$(git -C "$FIXTURE/hcl" write-tree)"
cat > "$FIXTURE/bin/dart" <<'STUB'
#!/usr/bin/env bash
set -euo pipefail
printf '%s\n' "$*" >> "$CHECK_LOG"
[[ ! -e pubspec_overrides.yaml && ! -e pubspec.lock ]]
[[ -f new-source ]]
case "$*" in
  'pub publish --dry-run') [[ "${PWD##*/}" == rohd ]] ;;
  'pub add --offline override:rohd:'*)
    [[ "${PWD##*/}" == hcl && -f "${PWD%/*}/rohd/new-source" ]]
    ;;
  'test test/formal --concurrency=2 --reporter=failures-only --no-retry')
    [[ "$ROHD_REQUIRE_LEAN" == 1 && "$ROHD_PREFER_PROOF" == 1 ]]
    exit "${FAIL_TEST:-0}"
    ;;
  *) exit 99 ;;
esac
STUB
chmod +x "$FIXTURE/bin/dart"
PATH="$FIXTURE/bin:$PATH" bash "$FIXTURE/rohd/tool/validation/check_hcl.sh" "$FIXTURE/hcl"
grep -Fq 'pub publish --dry-run' "$CHECK_LOG"
grep -Fq 'test test/formal' "$CHECK_LOG"
[[ "$(git -C "$FIXTURE/rohd" write-tree)" == "$before_rohd" ]]
[[ "$(git -C "$FIXTURE/hcl" write-tree)" == "$before_hcl" ]]
grep -Fq checkout-only "$FIXTURE/rohd/pubspec_overrides.yaml"
grep -Fq checkout-only "$FIXTURE/hcl/pubspec.lock"
status=0
FAIL_TEST=71 PATH="$FIXTURE/bin:$PATH" \
  bash "$FIXTURE/rohd/tool/validation/check_hcl.sh" "$FIXTURE/hcl" || status=$?
[[ "$status" == 71 ]]
echo 'Isolated HCL acceptance checks passed.'
