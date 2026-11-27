// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// scoreboard.dart
// Summarizes a `dart test --reporter json` log and the record of Lean
// checks, to track how long a regression takes and what it covers.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Usage, from the package whose tests were run:
//   dart test --reporter json > test.json
//   dart <rohd>/tool/validation/scoreboard.dart [--label NAME] test.json

import 'dart:convert';
import 'dart:io';

/// What one area of the test tree contributed.
class _Area {
  int tests = 0;
  int milliseconds = 0;
}

String _seconds(int milliseconds) => (milliseconds / 1000).toStringAsFixed(0);

/// The directory of Lean checks recorded for this user; see `LeanLedger`.
Directory _leanRecord() {
  final environment = Platform.environment;
  final override = environment['ROHD_LEAN_CACHE'];
  if (override != null && override.isNotEmpty) {
    return Directory(override);
  }
  final cache = environment['XDG_CACHE_HOME'];
  return Directory(cache != null && cache.isNotEmpty
      ? '$cache/rohd/lean'
      : '${environment['HOME']}/.cache/rohd/lean');
}

void main(List<String> arguments) {
  var label = '';
  final logs = <String>[];
  for (var i = 0; i < arguments.length; i++) {
    if (arguments[i] == '--label' && i + 1 < arguments.length) {
      label = arguments[++i];
    } else {
      logs.add(arguments[i]);
    }
  }
  if (logs.isEmpty) {
    stderr.writeln('Usage: scoreboard.dart [--label NAME] <test.json>...');
    exitCode = 64;
    return;
  }

  final areas = <String, _Area>{};
  final skipReasons = <String, int>{};
  var passed = 0;
  var failed = 0;
  var skipped = 0;
  var testMilliseconds = 0;
  var loadMilliseconds = 0;
  var wallMilliseconds = 0;

  for (final log in logs) {
    final suites = <int, String>{};
    final tests = <int, ({String name, int suite, int start})>{};
    var last = 0;
    for (final line in File(log).readAsLinesSync()) {
      final Object? decoded;
      try {
        decoded = jsonDecode(line);
      } on FormatException {
        continue;
      }
      if (decoded is! Map<String, dynamic>) {
        continue;
      }
      final time = decoded['time'];
      if (time is int && time > last) {
        last = time;
      }
      switch (decoded['type']) {
        case 'suite':
          final suite = decoded['suite'] as Map<String, dynamic>;
          suites[suite['id'] as int] = suite['path'] as String? ?? '';
        case 'testStart':
          final test = decoded['test'] as Map<String, dynamic>;
          tests[test['id'] as int] = (
            name: test['name'] as String,
            suite: test['suiteID'] as int,
            start: time as int
          );
        case 'print':
          if (decoded['messageType'] == 'skip') {
            final message = decoded['message'] as String;
            final end = message.indexOf('.');
            final reason = end < 0 ? message : message.substring(0, end);
            skipReasons[reason] = (skipReasons[reason] ?? 0) + 1;
          }
        case 'testDone':
          final test = tests[decoded['testID'] as int];
          if (test == null) {
            continue;
          }
          final elapsed = (time as int) - test.start;
          if (test.name.startsWith('loading ')) {
            loadMilliseconds += elapsed;
            continue;
          }
          if (decoded['hidden'] == true) {
            continue;
          }
          if (decoded['skipped'] == true) {
            skipped++;
          } else if (decoded['result'] == 'success') {
            passed++;
          } else {
            failed++;
          }
          testMilliseconds += elapsed;
          // The area is the directory under `test/`, or the file itself.
          final parts = (suites[test.suite] ?? '').split('/');
          final at = parts.indexOf('test');
          final area = at >= 0 && at + 1 < parts.length
              ? parts[at + 1].replaceAll('_test.dart', '')
              : '(other)';
          areas.putIfAbsent(area, _Area.new)
            ..tests += 1
            ..milliseconds += elapsed;
      }
    }
    wallMilliseconds += last;
  }

  final record = _leanRecord();
  var records = 0;
  var recordBytes = 0;
  if (record.existsSync()) {
    for (final file in record.listSync().whereType<File>()) {
      if (file.path.endsWith('.lean')) {
        records++;
      }
      recordBytes += file.lengthSync();
    }
  }

  stdout
    ..writeln('| ${label.isEmpty ? logs.join(' ') : label} '
        '| ${passed + failed + skipped} | $passed | $failed | $skipped '
        '| ${_seconds(testMilliseconds)} s | ${_seconds(loadMilliseconds)} s '
        '| ${(wallMilliseconds / 60000).toStringAsFixed(1)} min '
        '| $records, ${(recordBytes / 1e6).toStringAsFixed(1)} MB |')
    ..writeln()
    ..writeln('Columns: run | tests | passed | failed | skipped | test time '
        '| loading | wall | Lean checks recorded')
    ..writeln()
    ..writeln('| Area | Tests | Test time |')
    ..writeln('| --- | --- | --- |');
  final sorted = areas.entries.toList()
    ..sort((a, b) => b.value.milliseconds - a.value.milliseconds);
  for (final area in sorted) {
    stdout.writeln('| ${area.key} | ${area.value.tests} '
        '| ${_seconds(area.value.milliseconds)} s |');
  }
  if (skipReasons.isNotEmpty) {
    stdout
      ..writeln()
      ..writeln('| Skipped because | Tests |')
      ..writeln('| --- | --- |');
    for (final reason in skipReasons.entries) {
      stdout.writeln('| ${reason.key} | ${reason.value} |');
    }
  }
}
