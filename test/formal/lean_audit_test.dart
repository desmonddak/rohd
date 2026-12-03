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
    final workers = int.parse(Platform.environment['ROHD_LEAN_WORKERS'] ??
        '${(Platform.numberOfProcessors ~/ 2).clamp(1, 16)}');
    if (workers < 1) {
      throw ArgumentError.value(
          workers, 'ROHD_LEAN_WORKERS', 'Must be positive.');
    }
    final scratch = Directory.systemTemp.createTempSync('rohd_lean_audit_');
    var next = 0;
    Future<void> worker() async {
      while (next < records.length) {
        final index = next++;
        final record = records[index];
        final file = File('${scratch.path}/record_$index.lean')
          ..writeAsStringSync(record.text);
        final result = await Process.run(
          lake,
          ['env', 'lean', file.path],
          workingDirectory: leanProject.directory.path,
          environment: {
            'PATH': '${File(lake).parent.path}:'
                '${Platform.environment['PATH']}',
          },
        );
        final output = '${result.stdout}${result.stderr}';
        final passed = result.exitCode == 0 &&
            !RegExp('declaration uses .sorry.').hasMatch(output);
        if (passed != record.passed) {
          wrong.add('A check recorded as '
              '${record.passed ? 'passed' : 'rejected'} gave the other '
              'result:\n${record.text}\n$output');
        }
      }
    }

    await Future.wait([for (var i = 0; i < workers; i++) worker()]);
    scratch.deleteSync(recursive: true);
    expect(wrong, isEmpty, reason: wrong.join('\n'));
  }, timeout: Timeout.none);
}
