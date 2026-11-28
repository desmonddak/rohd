// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_outcomes_test.dart
// Tests of making Lean checks one by one for a caller that reports what
// became of each.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'dart:io';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/result_store.dart';
import 'package:test/test.dart';

class _Parity extends Module {
  _Parity(Logic a) : super(name: 'parity', definitionName: 'OutcomeParity') {
    a = addInput('a', a, width: a.width);
    addOutput('odd') <= a.xor();
  }
}

Future<LeanModel> _model(String name) async {
  final module = _Parity(Logic(width: 6));
  await module.build();
  return LeanModel(module, name: name);
}

void main() {
  late Directory records;

  setUp(() {
    records = Directory.systemTemp.createTempSync('rohd_lean_outcomes_');
    ResultStore.rootOverride = records;
  });

  tearDown(() {
    ResultStore.rootOverride = null;
    records.deleteSync(recursive: true);
  });

  tearDownAll(closeLeanSession);

  test('each check is reported by itself, and a pass is remembered', () async {
    if (findLake() == null) {
      markTestSkipped('Lean (lake) executable not found.');
      return;
    }
    final agrees = await _model('OutcomeAgrees');
    final disagrees = await _model('OutcomeDisagrees');
    LeanChecks checks() => LeanChecks()
      ..add(agrees, agrees.exhaustiveGuards(), suffix: 'Agrees')
      ..add(disagrees, 'theorem wrong : (1 : Nat) = 2 := by decide',
          suffix: 'Wrong');

    final first = await checks().each();
    expect(first.map((outcome) => outcome.name),
        ['OutcomeAgrees_Agrees', 'OutcomeDisagrees_Wrong']);
    expect(first[0].passed, isTrue);
    expect(first[0].reused, isFalse);
    expect(first[0].output, isEmpty);
    expect(first[1].passed, isFalse);
    expect(first[1].output, isNotEmpty);

    // Both are known the next time, with what Lean said.
    final second = await checks().each();
    expect(second[0].passed, isTrue);
    expect(second[0].reused, isTrue);
    expect(second[0].time, Duration.zero);
    expect(second[1].passed, isFalse);
    expect(second[1].reused, isTrue);
    expect(second[1].output, first[1].output);
  });

  test('a check that takes too long is abandoned, and the next is made',
      () async {
    if (findLake() == null) {
      markTestSkipped('Lean (lake) executable not found.');
      return;
    }
    final model = await _model('OutcomeSlow');
    final abandoned = (await (LeanChecks()
              ..add(model, model.exhaustiveGuards(), suffix: 'Slow'))
            .each(limit: const Duration(microseconds: 1)))
        .single;
    expect(abandoned.passed, isNull);
    expect(abandoned.reused, isFalse);
    expect(abandoned.output, contains('had not finished'));

    // Not tried again with hardly more time, but tried with much more, and
    // by a test, which gives it all the time it takes.
    final again = (await (LeanChecks()
              ..add(model, model.exhaustiveGuards(), suffix: 'Slow'))
            .each(limit: const Duration(microseconds: 1)))
        .single;
    expect(again.passed, isNull);
    expect(again.reused, isTrue);
    await expectLeanProofs(model, model.exhaustiveGuards(), suffix: 'Slow');

    final made = (await (LeanChecks()
              ..add(model, model.exhaustiveGuards(), suffix: 'Slow'))
            .each(limit: const Duration(minutes: 5)))
        .single;
    expect(made.passed, isTrue);
    expect(made.reused, isTrue);
  });
}
