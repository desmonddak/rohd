// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_ledger_test.dart
// Tests of what sets a recorded Lean check aside. Lean is not needed.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
library;

import 'dart:io';

import 'package:rohd/lean.dart';
import 'package:test/test.dart';

void main() {
  late Directory package;
  late Directory root;

  File source(String name) => File('${package.path}/lean/$name');

  /// A ledger that reads the files as they are now.
  LeanLedger ledger() =>
      LeanLedger(LeanProject.locate(package: package), root: root);

  // A check on ROHD's library alone, and one on this package's `Mine.Used`,
  // which imports `Mine.Beneath`.
  const alone = 'import Rohd.Core\nexample : True := trivial\n';
  const dependent = 'import Rohd.Core\nimport Mine.Used\n'
      'example : True := trivial\n';

  setUp(() {
    package = Directory.systemTemp.createTempSync('rohd_lean_ledger_');
    root = Directory.systemTemp.createTempSync('rohd_lean_ledger_root_');
    Directory('${package.path}/lean/Mine').createSync(recursive: true);
    source('lakefile.toml').writeAsStringSync('name = "mine"\n');
    source('Mine/Used.lean')
        .writeAsStringSync('import Mine.Beneath\ndef used := beneath\n');
    source('Mine/Beneath.lean').writeAsStringSync('def beneath := 1\n');
    source('Mine/Unused.lean').writeAsStringSync('def unused := 1\n');
  });

  tearDown(() {
    package.deleteSync(recursive: true);
    root.deleteSync(recursive: true);
  });

  test('a check is set aside only by a file that it imports', () {
    final before = ledger();
    expect(before.stampFor(alone), isNot(before.stampFor(dependent)));

    source('Mine/Unused.lean').writeAsStringSync('def unused := 2\n');
    var after = ledger();
    expect(after.stampFor(alone), before.stampFor(alone));
    expect(after.stampFor(dependent), before.stampFor(dependent));

    // Imported by a file that the check imports.
    source('Mine/Beneath.lean').writeAsStringSync('def beneath := 2\n');
    after = ledger();
    expect(after.stampFor(alone), before.stampFor(alone));
    expect(after.stampFor(dependent), isNot(before.stampFor(dependent)));
  });

  test('a check in the record kept with the package has passed', () {
    LeanLedger withRecord() => LeanLedger(LeanProject.locate(package: package),
        root: root, usesProvedRecord: true);
    final record = LeanProject.locate(package: package).provedRecord;
    expect(record.path, '${package.absolute.path}/test/formal/lean_proved.txt');

    // Nothing is recorded, with the package or for the user.
    final stamped = '${withRecord().stampFor(dependent)}\n$dependent';
    expect(withRecord().lookup(stamped), isNull);

    record
      ..createSync(recursive: true)
      ..writeAsStringSync('# What has passed.\n'
          '${LeanLedger.provedHash(stamped)}\n');
    // A ledger with its own root does not consult the package record.
    expect(ledger().lookup(stamped), isNull);
    final hits = LeanLedger.provedHits;
    expect(withRecord().lookup(stamped)?.passed, isTrue);
    expect(withRecord().hasCurrentPass(stamped), isTrue);
    expect(LeanLedger.provedHits, hits + 1);
    expect(ledger().records, [(text: stamped, passed: true)]);
    // The full check is now available for independent replay.
    expect(ledger().lookup(stamped)?.passed, isTrue);
    // Only exactly that text.
    expect(withRecord().lookup('$stamped\n'), isNull);

    // A file that the check imports changes its stamp, and so its text.
    source('Mine/Beneath.lean').writeAsStringSync('def beneath := 2\n');
    final restamped = '${withRecord().stampFor(dependent)}\n$dependent';
    expect(restamped, isNot(stamped));
    expect(withRecord().lookup(restamped), isNull);

    // What Lean rejected for the user is not overridden.
    withRecord().record(stamped, rejection: 'wrong');
    expect(withRecord().lookup(stamped)?.passed, isFalse);
  });

  test('how the project is set up sets every check aside', () {
    final before = ledger();
    final stamps = [before.stampFor(alone), before.stampFor(dependent)];
    source('lakefile.toml')
        .writeAsStringSync('name = "mine"\nleanOptions = {}\n');
    final after = ledger();
    expect(after.stampFor(alone), isNot(stamps[0]));
    expect(after.stampFor(dependent), isNot(stamps[1]));
  });

  test('only the checks that still stand are listed', () {
    var records = ledger();
    final checks = [
      for (final check in [alone, dependent])
        '${records.stampFor(check)}\n$check'
    ];
    for (final text in checks) {
      records.record(text);
      expect(records.hasCurrentPass(text), isTrue);
    }
    expect(records.records, hasLength(2));

    source('Mine/Used.lean').writeAsStringSync('def used := 3\n');
    records = ledger();
    expect(records.records.single.text, endsWith(alone));
    expect(records.hasCurrentPass(checks.first), isTrue);
    expect(records.hasCurrentPass(checks.last), isFalse);
    expect(
        records.lookup('${records.stampFor(dependent)}\n$dependent'), isNull);
  });

  test('parallel proof collectors retain every check', () async {
    final collected = Directory('${root.path}/passed')..createSync();
    final worker = File('${package.path}/collector.dart')
      ..writeAsStringSync(r'''
import 'dart:io';
import 'dart:isolate';
import 'package:rohd/lean.dart';

Future<void> main(List<String> args) async {
  await Future.wait([
    for (var isolate = 0; isolate < 2; isolate++)
      Isolate.run(() {
        final ledger = LeanLedger(LeanProject.locate(package: Directory(args[0])),
            root: Directory('${args[1]}/worker_${args[2]}_$isolate'),
            usesProvedRecord: true);
        for (var i = 0; i < 64; i++) {
          ledger.record('worker_${args[2]}_isolate_${isolate}_check_$i');
        }
      }),
  ]);
}
''');
    final results = await Future.wait([
      for (var i = 0; i < 4; i++)
        Process.run(Platform.resolvedExecutable, [
          '--packages=${Directory.current.path}/.dart_tool/package_config.json',
          worker.path,
          package.path,
          root.path,
          '$i',
        ], environment: {
          'ROHD_RECORD_PROOFS': collected.path
        }),
    ]);
    for (final result in results) {
      expect(result.exitCode, 0, reason: '${result.stderr}');
    }
    final found = {
      for (final file in collected.listSync(recursive: true).whereType<File>())
        ...LeanLedger.readProvedRecord(file)
    };
    final expected = {
      for (var i = 0; i < 4; i++)
        for (var j = 0; j < 2; j++)
          for (var k = 0; k < 64; k++)
            LeanLedger.provedHash('worker_${i}_isolate_${j}_check_$k')
    };
    expect(found.difference(expected), isEmpty);
    expect(expected.difference(found), isEmpty);
  }, timeout: const Timeout(Duration(minutes: 2)));
}
