#!/bin/bash

# Copyright (C) 2026 Intel Corporation
# SPDX-License-Identifier: BSD-3-Clause
#
# install_lean.sh
# Compatibility entrypoint for the shared local/CI Lean installer.
#
# 2026 November 24
# Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

set -euo pipefail

exec bash "$(dirname "${BASH_SOURCE[0]}")/../validation/install_lean.sh" "$@"
