#!/bin/bash

# Copyright (C) 2026 Intel Corporation
# SPDX-License-Identifier: BSD-3-Clause
#
# install_lean.sh
# GitHub Actions step: Install the Lean 4 toolchain used by the formal checks.
#
# 2026 November 24
# Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

set -euo pipefail

# The toolchain version is pinned by lean/lean-toolchain; elan installs it on
# first use. Lean core includes `bv_decide` (with a bundled CaDiCaL), so no
# Mathlib download is required.
curl -sSf https://elan.lean-lang.org/elan-init.sh -o /tmp/elan-init.sh
sh /tmp/elan-init.sh -y --default-toolchain none
rm -f /tmp/elan-init.sh

export PATH="$HOME/.elan/bin:$PATH"
if [[ -n "${GITHUB_PATH:-}" ]]; then
    echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
fi

# Install the pinned toolchain and build the hand-written libraries, which
# the Lean processes that tests start import.
cd "$(dirname "$0")/../../lean"
lake build
lean --version
