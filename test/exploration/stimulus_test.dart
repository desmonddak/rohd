// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// stimulus_test.dart
// Tests of the inputs made up for a module from its ports alone.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
library;

import 'dart:io';

import 'package:rohd/rohd.dart';
import 'package:rohd/src/exploration/stimulus.dart';
import 'package:rohd/src/utilities/result_store.dart';
import 'package:rohd/src/utilities/simcompare.dart';
import 'package:test/test.dart';

import 'exploration_test_modules.dart';

void main() {
  tearDown(Simulator.reset);

  test('a small module with no clock is given every input', () async {
    final module = Chain(Logic(width: 4), stages: 1, enable: Logic());
    await module.build();
    final stimulus = await Stimulus.apply(module);
    expect(stimulus.kind, 'every input');
    expect(stimulus.records, hasLength(32));
    expect(stimulus.clocks, isEmpty);
    expect(stimulus.unknownOutputs, isEmpty);
    expect(
        stimulus.records.map((record) => '${record.inputs['a']!.toInt()} '
            '${record.inputs['enable']!.toInt()}'),
        {
          for (var a = 0; a < 16; a++)
            for (var enable = 0; enable < 2; enable++) '$a $enable'
        });
    // 0b0110 ANDed with itself turned by one bit, when enabled.
    final record = stimulus.records.firstWhere((record) =>
        record.inputs['a']!.toInt() == 6 &&
        record.inputs['enable']!.toInt() == 1);
    expect(record.outputs['y']!.toInt(), 6 & 3);
    expect(SimCompare.iverilogVector(module, stimulus.vectors), isTrue);
  });

  test('a wide one is given its limits and random values', () async {
    final module = Chain(Logic(width: 70), stages: 2);
    await module.build();
    final stimulus = await Stimulus.apply(module, samples: 40);
    expect(stimulus.kind, 'sampled inputs');
    expect(stimulus.records, hasLength(40));
    final values = {
      for (final record in stimulus.records) record.inputs['a']!.toBigInt()
    };
    expect(
        values,
        containsAll([
          BigInt.zero,
          BigInt.one,
          (BigInt.one << 70) - BigInt.one,
          BigInt.one << 69,
          BigInt.one << 64,
          (BigInt.one << 32) - BigInt.one,
        ]));
    expect(values.length, greaterThan(20));

    // The same inputs every time.
    final again = await Stimulus.apply(module, samples: 40);
    expect([for (final record in again.records) record.inputs['a']],
        [for (final record in stimulus.records) record.inputs['a']]);
  });

  test('one with a clock is run from reset', () async {
    final module = Tally(Logic(), Logic(), Logic());
    final clk = Stimulus.attachClock(module);
    expect(clk, isNotNull);
    await module.build();
    final stimulus = await Stimulus.apply(module, clk: clk, cycles: 20);
    expect(stimulus.kind, 'a trace from reset');
    expect(stimulus.clocks, {'clk'});
    expect(stimulus.records, hasLength(20));
    expect(
        stimulus.records
            .take(3)
            .map((record) => record.inputs['reset']!.toInt()),
        everyElement(1));
    expect(
        stimulus.records
            .skip(3)
            .map((record) => record.inputs['reset']!.toInt()),
        everyElement(0));

    // The count follows the enables since reset.
    var count = 0;
    for (final record in stimulus.records.skip(3)) {
      expect(record.outputs['count']!.toInt(), count);
      count = (count + record.inputs['enable']!.toInt()) % 16;
    }
    expect(count, greaterThan(2));
    expect(stimulus.unknownOutputs, isEmpty);

    // A cycle is a vector with the clock low and one that raises it.
    expect(stimulus.vectors, hasLength(40));
    expect(SimCompare.iverilogVector(module, stimulus.vectors), isTrue);
  });

  test('an input tied to a constant is left as it is', () async {
    final module = Chain(Logic(width: 4), stages: 1, enable: Const(1));
    await module.build();
    final stimulus = await Stimulus.apply(module);
    expect(stimulus.records, hasLength(16));
    expect(stimulus.records.map((record) => record.inputs['enable']!.toInt()),
        everyElement(1));
  });

  test('reuse preserves unknown bits and invalidates on Dart or RTL changes',
      () async {
    final root = Directory.systemTemp.createTempSync('rohd_stimulus_reuse_');
    ResultStore.rootOverride = root;
    addTearDown(() {
      ResultStore.rootOverride = null;
      root.deleteSync(recursive: true);
    });

    var drives = 0;
    Future<Stimulus> apply(String code, LogicValue value,
        {bool invertedRtl = false}) async {
      final module = _BehavioralBit(Logic(), value, () => drives++,
          invertedRtl: invertedRtl);
      await module.build();
      final stimulus = await Stimulus.apply(module, reuseKey: code);
      return stimulus;
    }

    List<List<Map<String, LogicValue>>> rows(Stimulus observations) => [
          for (final row in observations.records) [row.inputs, row.outputs]
        ];
    final first = await apply('dart-v1', LogicValue.z);
    expect(first.records.map((row) => row.outputs['y']),
        everyElement(LogicValue.z));
    final made = drives;
    expect(made, greaterThan(0));
    final warm = await apply('dart-v1', LogicValue.z);
    expect(warm.reused, isTrue);
    expect(rows(warm), rows(first));
    expect(drives, made);

    final changedCode = await apply('dart-v2', LogicValue.one);
    expect(changedCode.reused, isFalse);
    expect(changedCode.records.map((row) => row.outputs['y']),
        everyElement(LogicValue.one));
    expect(drives, greaterThan(made));

    final changedRtl =
        await apply('dart-v2', LogicValue.one, invertedRtl: true);
    expect(changedRtl.reused, isFalse);
  });

  test('state with no clock to be found is refused', () async {
    final module = _Unclocked(Logic(), Logic());
    expect(Stimulus.attachClock(module), isNull);
    await module.build();
    expect(Stimulus.holdsState(module), isTrue);
    expect(() => Stimulus.apply(module), throwsStateError);
  });
}

/// Its RTL stays fixed when its Dart-side behavior changes.
class _BehavioralBit extends Module with SystemVerilog {
  final bool invertedRtl;

  _BehavioralBit(Logic value, LogicValue reply, void Function() observed,
      {required this.invertedRtl})
      : super(definitionName: 'BehavioralBit') {
    final input = addInput('a', value);
    final output = addOutput('y')..put(reply);
    input.glitch.listen((_) {
      observed();
      output.put(reply);
    });
  }

  @override
  String definitionVerilog(String definitionType) =>
      'module $definitionType(input a, output y); '
      'assign y = ${invertedRtl ? '~a' : 'a'}; endmodule';
}

/// A flop whose clock is not named as one.
class _Unclocked extends Module {
  _Unclocked(Logic tick, Logic d) : super(name: 'unclocked') {
    tick = addInput('tick', tick);
    d = addInput('d', d);
    addOutput('q') <= flop(tick, d);
  }
}
