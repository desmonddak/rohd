// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_audit_test.dart
// Runs Lean, by itself, on every check that is recorded as made.
//
// 2026 November 25
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
library;

import 'dart:io';

import 'package:rohd/lean.dart';
import 'package:test/test.dart';

void main() {
  // A check is recorded once Lean's language server has accepted it among
  // the other checks of its test file. Each record is a Lean file that
  // stands alone, so the record can be confirmed independently: a fresh
  // Lean process per record, which shares nothing with any other check.
  // This takes as long as making every check from nothing, several at a
  // time, so it runs only on request.
  test('every recorded check gives the recorded result by itself', () async {
    final lake = findLake();
    if (Platform.environment['ROHD_LEAN_AUDIT'] != '1' || lake == null) {
      markTestSkipped('Set ROHD_LEAN_AUDIT=1, with Lean installed, to run.');
      return;
    }
    final records = LeanLedger(leanProject).records;
    expect(records, isNotEmpty,
        reason: 'Run the tests in test/formal first to record checks.');
    final wrong = <String>[];
    var next = 0;
    Future<void> worker() async {
      while (next < records.length) {
        final record = records[next++];
        final result = await Process.run(
          lake,
          ['env', 'lean', record.file.absolute.path],
          workingDirectory: leanProjectDirectory.path,
          environment: {
            'PATH': '${File(lake).parent.path}:'
                '${Platform.environment['PATH']}',
          },
        );
        final output = '${result.stdout}${result.stderr}';
        final passed = result.exitCode == 0 &&
            !RegExp('declaration uses .sorry.').hasMatch(output);
        if (passed != record.passed) {
          wrong.add('${record.file.path} is recorded as '
              '${record.passed ? 'passed' : 'rejected'}:\n$output');
        }
      }
    }

    await Future.wait([
      for (var i = 0; i < (Platform.numberOfProcessors ~/ 2).clamp(1, 16); i++)
        worker()
    ]);
    expect(wrong, isEmpty, reason: wrong.join('\n'));
  }, timeout: Timeout.none);
}
