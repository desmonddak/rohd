// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_proved.dart
// Writing a package's record of the Lean checks that its tests make and
// Lean has passed.
//
// 2026 November 29
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:io';

import 'package:rohd/src/formal/lean_engine.dart';
import 'package:rohd/src/formal/lean_project.dart';

/// What a test file that makes Lean checks calls.
final _makesChecks = RegExp('expectLeanProofs|LeanChecks|proveLeanClaims|'
    'expectCompleteChecks|checkCompletely');

const _header = '''
# The SHA-256 of each Lean check that the tests of this package make and
# Lean has passed. A check listed here is not made again, so a new checkout
# makes only those that have changed; ROHD_IGNORE_CACHE=1 makes them all.
# Written by `dart run tool/validation/record_proofs.dart`. Do not edit.
''';

/// Runs the tests of the package in the current directory that make Lean
/// checks, and writes the package's record of those that passed
/// ([LeanProject.provedRecord]), which [LeanLedger] consults. Returns the
/// exit code for a tool that does this: nonzero if a test failed, in which
/// case the record is left as it was.
///
/// Every theorem is made or reused, including those of obligations that
/// would be enumerated, and Lean must be installed.
///
/// [arguments] are paths of test files or directories, by default `test`,
/// and these options:
///
/// - `--check`: write nothing, and return 1 if the record is not what
///   would be written.
/// - `--`: what follows is given to `dart test`.
///
/// With paths the checks found are added to the record, since the other
/// tests were not run. Without, the record is replaced, which drops the
/// checks that are no longer made.
Future<int> recordProvedChecks(List<String> arguments) async {
  var check = false;
  var passedOn = <String>[];
  final paths = <String>[];
  for (var index = 0; index < arguments.length; index++) {
    switch (arguments[index]) {
      case '--check':
        check = true;
      case '--':
        passedOn = arguments.sublist(index + 1);
        index = arguments.length;
      default:
        paths.add(arguments[index]);
    }
  }
  final files = <String>[];
  for (final path in paths.isEmpty ? ['test'] : paths) {
    final found = FileSystemEntity.isDirectorySync(path)
        ? Directory(path)
            .listSync(recursive: true)
            .whereType<File>()
            .map((file) => file.path)
            .where((file) => file.endsWith('_test.dart'))
        : [path];
    files.addAll(found
        .where((file) => _makesChecks.hasMatch(File(file).readAsStringSync())));
  }
  files.sort();
  if (files.isEmpty) {
    stderr.writeln('No test file that makes Lean checks was found.');
    return 1;
  }

  final scratch = Directory.systemTemp.createTempSync('rohd_proved_');
  try {
    final collected = Directory('${scratch.path}/passed')..createSync();
    final process = await Process.start(Platform.resolvedExecutable,
        ['test', '--reporter=failures-only', ...passedOn, ...files],
        environment: {
          'ROHD_RECORD_PROOFS': collected.path,
          'ROHD_REQUIRE_LEAN': '1',
          'ROHD_PREFER_PROOF': '1',
        },
        mode: ProcessStartMode.inheritStdio);
    final code = await process.exitCode;
    if (code != 0) {
      stderr.writeln('A test failed: the record is left as it was.');
      return code;
    }
    final record = LeanProject.locate().provedRecord;
    final before = LeanLedger.readProvedRecord(record);
    final found = {
      for (final file in collected.listSync(recursive: true).whereType<File>())
        ...LeanLedger.readProvedRecord(file)
    };
    final after = paths.isEmpty ? found : {...before, ...found};
    final added = after.difference(before).length;
    final dropped = before.difference(after).length;
    stdout.writeln('${files.length} test files made ${found.length} checks '
        'that passed: $added to add to the record and $dropped to drop.');
    if (check) {
      for (final hash in after.difference(before).toList()..sort()) {
        stdout.writeln('Missing proof record: $hash');
      }
      for (final hash in before.difference(after).toList()..sort()) {
        stdout.writeln('Obsolete proof record: $hash');
      }
      return added + dropped == 0 ? 0 : 1;
    }
    if (added + dropped > 0 || !record.existsSync()) {
      record.parent.createSync(recursive: true);
      record.writeAsStringSync(
          '$_header${(after.toList()..sort()).join('\n')}\n');
    }
    return 0;
  } finally {
    scratch.deleteSync(recursive: true);
  }
}
