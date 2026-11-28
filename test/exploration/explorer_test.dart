// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// explorer_test.dart
// Tests of exploring classes of module with nothing but the classes.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 5))
library;

import 'dart:convert';
import 'dart:io';

import 'package:rohd/exploration.dart';
import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/result_store.dart';
import 'package:test/test.dart';

import 'exploration_test_builders.g.dart';
import 'exploration_test_modules.dart';

void main() {
  late Directory records;

  setUp(() {
    // Nothing is known from an earlier run, and nothing is left for one.
    records = Directory.systemTemp.createTempSync('rohd_explorer_');
    ResultStore.rootOverride = records;
  });

  tearDown(() async {
    ResultStore.rootOverride = null;
    records.deleteSync(recursive: true);
    await Simulator.reset();
  });

  // Signatures as generate_builders.dart wrote them, by class.
  final signatures = [
    for (final name in const ['Chain', 'Tally', 'Shaped', 'Selector'])
      testSignatures.firstWhere((signature) => signature.name == name)
  ];

  // Without Lean, so that the test needs only Icarus Verilog.
  // And with time to spare, so that every run tries the same.
  Explorer explorer({bool lean = false}) => Explorer(
      lean: lean,
      maxPoints: 60,
      elaboration: const Duration(seconds: 30),
      budget: const Duration(seconds: 60));

  test('an error that blames an argument is a rejection', () {
    expect(Explorer.rejects(ArgumentError('Widths must match.')), isTrue);
    expect(Explorer.rejects(UnsupportedException('Not supported.')), isTrue);
    // What an index out of range throws, where nothing was meant.
    expect(Explorer.rejects(RangeError.index(4, const [1, 2])), isFalse);
    expect(Explorer.rejects(RangeError.range(0, 1, null)), isFalse);
    expect(Explorer.rejects(StateError('Broken.')), isFalse);
  });

  test('each class is built, divided into regions and checked', () async {
    final reports = await explorer().explore(signatures);
    expect(reports.map((report) => report.name),
        ['Chain', 'Tally', 'Shaped', 'Selector']);
    final chain = reports[0];
    expect(chain.how, 'from its signature');
    expect(chain.fromSignature, isTrue);

    // Each knob was varied by itself, and the constructor's own refusals
    // are told from other errors.
    final width = chain.knobs['a.width']!;
    expect(width.kind, 'width');
    expect(width.start, 8);
    expect(width.accepted, containsAll([3, 8, 9, 17]));
    expect(width.rejected, [1, 2]);
    final stages = chain.knobs['stages']!;
    expect(stages.accepted, containsAll([1, 2, 9, 16]));
    expect(stages.failed, [0]);
    expect(chain.failures.keys, ['RangeError']);
    expect(chain.failures['RangeError']!.at, contains('`stages` 0'));
    expect(chain.knobs['operation']!.accepted,
        unorderedEquals(ChainOperation.values));
    expect(chain.rejected, greaterThanOrEqualTo(2));
    expect(chain.built, greaterThan(40));

    // One stage has an output of one bit, and the two operations differ:
    // more than two regions, each examined at its smallest.
    expect(chain.regions.length, greaterThan(2));
    // The widths and the stages are numbers that follow laws, found on
    // more configurations than determine them.
    expect(
        chain.regions.any((region) =>
            region.linear > 0 && region.unexplained == 0 && region.tested > 3),
        isTrue);
    expect(
        chain.checks
            .where((check) => check.role.endsWith('its smallest'))
            .length,
        chain.regions.length);
    expect(chain.outcomes.keys, [CheckOutcome.agrees]);
    expect(chain.checks.map((check) => check.what).toSet(),
        {'SystemVerilog in Icarus Verilog'});
    expect(chain.checks.every((check) => !check.reused), isTrue);
    expect(chain.findings, isEmpty);
    expect(chain.suggestion, contains('reference function'));

    // A module with a clock is run from reset.
    final tally = reports[1];
    expect(tally.knobs.keys, ['width']);
    expect(tally.checks, isNotEmpty);
    expect(tally.checks.first.stimulus, 'a trace from reset, 48 cycles');
    expect(tally.outcomes.keys, [CheckOutcome.agrees]);

    final selector = reports[3];
    expect(selector.fromSignature, isTrue);
    expect(selector.rejected, greaterThan(0));
    expect(selector.outcomes.keys, [CheckOutcome.agrees]);
  });

  test('a class that cannot be made up is examined through an example',
      () async {
    final alone = (await explorer().explore([signatures[2]])).single;
    expect(alone.examined, isFalse);
    expect(alone.obstacle, 'a function is needed at widthOf');
    expect(alone.suggestion, startsWith('An example builder'));

    final reports = await explorer().explore([
      signatures[1],
      signatures[2]
    ], examples: {
      'a doubling': () => Shaped(Logic(width: 4), (width) => 2 * width),
      'never used': () => Tally(Logic(), Logic(), Logic()),
    });
    final shaped = reports[1];
    expect(shaped.how, 'from the example a doubling');
    expect(shaped.examined, isTrue);
    expect(shaped.fromSignature, isFalse);
    expect(shaped.obstacle, 'a function is needed at widthOf');
    expect(shaped.checks.single.outcome, CheckOutcome.agrees);
    expect(shaped.checks.single.stimulus, 'every input, 16 of them');
    expect(reports[0].how, 'from its signature');
  });

  test('a second run finds its checks known', () async {
    Future<ComponentReport> exploreWith(String sourceKey) async =>
        (await explorer()
                .explore([signatures[1]], simulationSources: sourceKey))
            .single;

    final first = await exploreWith('Tally source v1');
    final second = await exploreWith('Tally source v1');
    expect(first.reusedStimuli, 0);
    expect(second.reusedStimuli, greaterThan(0));
    expect(first.checks.any((check) => !check.reused), isTrue);
    // How far a class is explored depends on how long building takes, so
    // only the configurations checked in both runs are compared.
    final before = {
      for (final check in first.checks)
        if (check.outcome == CheckOutcome.agrees) check.at
    };
    final again = second.checks
        .where((check) =>
            check.outcome == CheckOutcome.agrees && before.contains(check.at))
        .toList();
    expect(again, isNotEmpty);
    expect(again.every((check) => check.reused), isTrue);

    final changed = await exploreWith('Tally source v2');
    expect(changed.reusedStimuli, 0);
    // The independently keyed backend may still reuse identical vectors.
    expect(changed.checks.any((check) => check.reused), isTrue);
  });

  test('what there is no time for is pending', () async {
    final report = (await Explorer(lean: false, budget: Duration.zero)
            .explore([signatures[0]]))
        .single;
    expect(report.outcomes.keys, [CheckOutcome.pending]);
    expect(report.suggestion, contains('pending'));
  });

  test('the reports are written, and read again', () async {
    final reports = await explorer().explore([signatures[1], signatures[2]]);
    final directory = Directory('${records.path}/reports');
    final index = ComponentReport.write(reports, directory, title: 'Tried');
    expect(index.readAsStringSync(), contains('# Tried'));
    expect(index.readAsStringSync(),
        contains('| Built from the signature alone | 1 |'));
    expect(index.readAsStringSync(), contains('| a function is needed | 1 |'));
    final page = File('${directory.path}/Tally.md').readAsStringSync();
    expect(page, contains('| `width` | number | 4 |'));
    expect(page, contains('## Regions'));

    final read = [
      for (final report in jsonDecode(
              File('${directory.path}/exploration.json').readAsStringSync())
          as List)
        ComponentReport.fromJson(report as Map<String, dynamic>)
    ];
    expect(read.map((report) => report.toMarkdown()),
        reports.map((report) => report.toMarkdown()));
  });

  test('a Lean model is compared on the same inputs', () async {
    if (findLake() == null) {
      markTestSkipped('Lean (lake) executable not found.');
      return;
    }
    final reports =
        await explorer(lean: true).explore([signatures[1], signatures[3]]);
    for (final report in reports) {
      final lean =
          report.checks.where((check) => check.what == 'Lean model').toList();
      // A counter of no bits has no model, and says so.
      expect(lean.map((check) => check.outcome), contains(CheckOutcome.agrees));
      expect(
          lean.where((check) =>
              check.outcome == CheckOutcome.disagrees ||
              check.outcome == CheckOutcome.notAccepted),
          isEmpty,
          reason: lean.map((check) => check.detail).join('\n'));
    }
  }, timeout: const Timeout(Duration(minutes: 5)));
}
