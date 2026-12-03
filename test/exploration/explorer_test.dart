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

  test('a small boundary seed can build a zero-indexed singleton', () async {
    final signature = ModuleSignature('IndexedSingleton', 'test.dart', (args) {
      final indices = args.list('indices', (_) => args.number('indices[]'));
      if (indices.length != 1 || indices.single != 0) {
        throw ArgumentError('The only source index in a singleton is zero.');
      }
      return Chain(Logic(width: 3), stages: 1);
    });
    final report = (await Explorer(lean: false, budget: Duration.zero)
            .explore([signature]))
        .single;
    expect(report.fromSignature, isTrue);
    expect(report.knobs['indices.length']!.start, 1);
    expect(report.knobs['indices[]']!.start, 0);
  });

  test('discovery skips the sweep but replays the exact representatives',
      () async {
    final builds = <(int, ChainOperation, bool)>[];
    ModuleSignature signature() =>
        ModuleSignature('Chain', 'test.dart', (args) {
          final stages = args.number('stages');
          if (stages <= 0) {
            throw ArgumentError.value(stages, 'stages');
          }
          final op = args.choice('op', ChainOperation.values);
          final invert = args.pick('mode', const {'01': false, '02': true});
          builds.add((stages, op, invert));
          return Chain(Logic(width: 3),
              stages: stages, operation: op, invert: invert);
        });

    // Compare complete replays rather than which checks fit a time budget.
    Future<ComponentReport> exploreWith(String source,
            {int limit = 12}) async =>
        (await Explorer(
                    lean: false,
                    maxPoints: limit,
                    elaboration: const Duration(seconds: 30),
                    budget: const Duration(minutes: 5))
                .explore([signature()], discoverySources: source))
            .single;

    final cold = await exploreWith('v1');
    expect(cold.reusedDiscovery, isFalse);
    expect(cold.outcomes.keys, [CheckOutcome.agrees]);
    final coldRepresentatives =
        builds.sublist(builds.length - cold.checks.length);
    expect(coldRepresentatives.map((b) => b.$2).toSet(),
        ChainOperation.values.toSet());
    expect(builds.length, greaterThan(coldRepresentatives.length));

    builds.clear();
    final warm = await exploreWith('v1');
    expect(warm.reusedDiscovery, isTrue);
    expect(warm.built, cold.built);
    expect(warm.regions.map((r) => r.toJson()),
        cold.regions.map((r) => r.toJson()));
    expect(warm.knobs['mode']!.accepted, ['01', '02']);
    expect(builds, coldRepresentatives);
    expect(warm.checks.map((c) => (c.at, c.outcome)),
        cold.checks.map((c) => (c.at, c.outcome)));
    expect(
        warm.checks,
        everyElement(
            isA<CheckReport>().having((c) => c.reused, 'reused', isTrue)));

    expect((await exploreWith('v2')).reusedDiscovery, isFalse);
    expect((await exploreWith('v1', limit: 6)).reusedDiscovery, isFalse);
  });

  test('a discovery stopped by time is not replayed', () async {
    final explorer = Explorer(
        lean: false, budget: Duration.zero, elaboration: Duration.zero);
    for (var run = 0; run < 2; run++) {
      final report = (await explorer
              .explore([signatures[1]], discoverySources: 'timed Tally'))
          .single;
      expect(report.fromSignature, isTrue);
      expect(report.reusedDiscovery, isFalse);
    }
  });

  test('Lean translation replay requires its authoritative passing record',
      () async {
    if (findLake() == null) {
      markTestSkipped('Lean (lake) executable not found.');
      return;
    }
    Future<ComponentReport> runOne() async => (await Explorer(
                maxPoints: 1,
                budget: const Duration(seconds: 30),
                systemVerilog: false)
            .explore([signatures[1]], simulationSources: 'Tally observation'))
        .single;

    final first = await runOne();
    expect(first.checks.single.outcome, CheckOutcome.agrees);
    expect(first.reusedLeanTranslations, 0);
    final cached = await runOne();
    expect(cached.checks.single.reused, isTrue);
    expect(cached.reusedLeanTranslations, 1);
    ResultStore('lean').directory.deleteSync(recursive: true);

    final rechecked = await runOne();
    expect(rechecked.reusedStimuli, 1);
    expect(rechecked.reusedLeanTranslations, 0);
    expect(rechecked.checks.single.reused, isFalse);
    expect(rechecked.checks.single.outcome, CheckOutcome.agrees);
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
