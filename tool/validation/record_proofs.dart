// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// record_proofs.dart
// Writes the record of the Lean checks that the tests make and Lean has
// passed, which is kept with the sources so that they are not made again.
//
// 2026 November 29
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:io';

import 'package:rohd/lean.dart';

/// Usage: `dart run tool/validation/record_proofs.dart [--check] [PATH ...]
/// [-- ARGUMENT ...]`; see [recordProvedChecks].
Future<void> main(List<String> arguments) async {
  exitCode = await recordProvedChecks(arguments);
}
