// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_complete_check_test.dart
// Tests of checking an obligation completely by the cheaper of enumeration
// and a Lean proof.
//
// 2026 November 28
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'dart:io';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/result_store.dart';
import 'package:test/test.dart';

class _And extends Module {
  _And(Logic a, Logic b) : super(name: 'and', definitionName: 'CompleteAnd') {
    a = addInput('a', a, width: 3);
    b = addInput('b', b, width: 3);
    addOutput('y', width: 3) <= a & b;
  }
}

/// A three-bit AND with the cases given to its enumeration, in order.
class _Fixture {
  final String name;
  final Logic a = Logic(width: 3);
  final Logic b = Logic(width: 3);
  late final _And module = _And(a, b);
  final List<int> visited = [];

  /// How many times the claim was prepared.
  int preparations = 0;

  _Fixture(this.name);

  /// The claim that the output is [operator] of the inputs.
  Future<LeanChecks> checks({String operator = '&&&'}) async {
    preparations++;
    if (!module.hasBuilt) {
      await module.build();
    }
    final model = LeanModel(module, name: name);
    return LeanChecks()..add(model, '''
theorem ${name}_and (a b : BitVec 3) :
    (${model.topName} a b).y = a $operator b := by
  ${model.bvDecideTactic()}
''');
  }

  CompleteObligation obligation(
          {String operator = '&&&',
          bool enumerate = true,
          bool prove = true,
          bool requiresTheorem = false}) =>
      CompleteObligation(name,
          cases: enumerate ? BigInt.from(64) : null,
          check: enumerate
              ? (index) {
                  final value = index.toInt();
                  visited.add(value);
                  a.put(value & 7);
                  b.put(value >> 3);
                  expect(module.output('y').value.toInt(),
                      (value & 7) & (value >> 3));
                }
              : null,
          proof: prove ? () => checks(operator: operator) : null,
          requiresTheorem: requiresTheorem);
}

/// Records that preparing the theorems of the obligation [name] took
/// [microseconds], in the way that [checkCompletely] does.
void _recordPreparing(String name, int microseconds) => ResultStore('lean-cost')
    .record('$name (preparing)', output: '$microseconds');

void main() {
  late Directory records;
  final lean = findLake() != null;

  setUpAll(() {
    records = Directory.systemTemp.createTempSync('rohd_complete_check_');
    ResultStore.rootOverride = records;
    // The choices tested here are those made when nothing is preferred.
    preferProofOverride = false;
  });

  tearDownAll(() async {
    await closeLeanSession();
    ResultStore.rootOverride = null;
    preferProofOverride = null;
    records.deleteSync(recursive: true);
  });

  test('enumeration covers every case when there is no theorem', () async {
    final sampled = _Fixture('CompleteSampled');
    final outcome = (await checkCompletely([sampled.obligation(prove: false)],
            sampleCases: 8))
        .single;
    expect(outcome.method, ValidationMethod.exhaustive);
    expect(outcome.passed, isTrue);
    // One case and the sample a few times to cost it, then every case once.
    expect(sampled.visited.length, greaterThan(1 + 16 + 64));
    expect(sampled.visited.sublist(sampled.visited.length - 64),
        List.generate(64, (index) => index));

    // A sample as large as the domain is the enumeration.
    final whole = _Fixture('CompleteWhole');
    await checkCompletely([whole.obligation(prove: false)], sampleCases: 64);
    expect(whole.visited, List.generate(64, (index) => index));
  });

  test('a domain beyond the budget is not said to be checked', () async {
    final outcome = (await checkCompletely([
      CompleteObligation('CompleteVast',
          cases: BigInt.one << 200, check: (index) {})
    ]))
        .single;
    expect(outcome.method, isNull);
    expect(outcome.passed, isNull);
    expect(outcome.exhaustiveEstimate! > BigInt.from(20000000), isTrue);
  });

  test('the cheaper complete method is chosen, and a proof is reused',
      () async {
    if (!lean) {
      markTestSkipped('Lean (lake) executable not found.');
      return;
    }
    // Nothing is recorded: 64 cases cost less than an unmeasured proof.
    final fresh = _Fixture('CompleteCheap');
    final first = (await expectCompleteChecks([fresh.obligation()])).single;
    // Requiring Lean does not change that: every case is a proof.
    expect(first.method, ValidationMethod.exhaustive);
    expect(first.passed, isTrue);
    expect((await fresh.checks()).recorded, [null]);

    // A premise of another proof is proved whatever enumeration costs.
    final premise = _Fixture('CompleteCheap');
    final second = (await expectCompleteChecks(
            [premise.obligation(requiresTheorem: true)]))
        .single;
    expect(second.method, ValidationMethod.proof);
    expect(second.reused, isFalse);
    expect(second.passed, isTrue);

    // Once recorded, the proof costs nothing and the cases are not run,
    // where preparing it costs less than they would.
    _recordPreparing('CompleteCheap', 0);
    final again = _Fixture('CompleteCheap');
    final third = (await expectCompleteChecks([again.obligation()])).single;
    expect(third.method, ValidationMethod.proof);
    expect(third.reused, isTrue);
    expect(third.proofEstimate, Duration.zero);
    expect(again.visited.toSet().length, lessThan(64));
  });

  test('preferring proofs makes the theorem of an enumerable obligation',
      () async {
    if (!lean) {
      markTestSkipped('Lean (lake) executable not found.');
      return;
    }
    preferProofOverride = true;
    addTearDown(() => preferProofOverride = false);
    final fixture = _Fixture('CompletePreferred');
    final outcome = (await expectCompleteChecks([fixture.obligation()])).single;
    expect(outcome.method, ValidationMethod.proof);
    expect(outcome.passed, isTrue);
    expect((await fixture.checks()).recorded, [true]);
  });

  test('an obligation enumerated before and unchanged is proved once',
      () async {
    if (!lean) {
      markTestSkipped('Lean (lake) executable not found.');
      return;
    }
    // The theorem is looked at each time, as one is that costs less to
    // prepare than its cases cost to check.
    Future<CompleteOutcome> run({String operator = '&&&'}) async {
      _recordPreparing('CompleteAgain', 0);
      return (await expectCompleteChecks(
              [_Fixture('CompleteAgain').obligation(operator: operator)]))
          .single;
    }

    // Nothing recorded: enumerated, as the cheaper.
    expect((await run()).method, ValidationMethod.exhaustive);

    // The same theorem again: proved, and then free.
    final bought = await run();
    expect(bought.method, ValidationMethod.proof);
    expect(bought.reused, isFalse);
    expect(bought.reason, contains('Enumerated before'));
    expect((await run()).reused, isTrue);

    // A different theorem under the name is new, and is enumerated.
    expect((await run(operator: '|||')).method, ValidationMethod.exhaustive);
  });

  test('what a proof took when last made decides against enumeration',
      () async {
    if (!lean) {
      markTestSkipped('Lean (lake) executable not found.');
      return;
    }
    final costs = ResultStore('lean-cost');
    final quick = _Fixture('CompleteQuick');
    costs.record(quick.name, output: '1');
    _recordPreparing(quick.name, 0);
    final proved = (await expectCompleteChecks([quick.obligation()])).single;
    expect(proved.method, ValidationMethod.proof);
    expect(proved.reused, isFalse);
    // The record now holds what Lean took.
    expect(int.parse(costs.lookup(quick.name)!.output), greaterThan(1));

    final slow = _Fixture('CompleteSlow');
    costs.record(slow.name,
        output: '${const Duration(hours: 1).inMicroseconds}');
    final enumerated = (await expectCompleteChecks([slow.obligation()])).single;
    expect(enumerated.method, ValidationMethod.exhaustive);
    expect(enumerated.proofEstimate, const Duration(hours: 1));
    expect(slow.preparations, 1);

    // A proof that takes longer to prepare than the cases are known to
    // take to check is not prepared, though it is recorded as made.
    await expectCompleteChecks(
        [_Fixture('CompleteSpared').obligation(prove: false)]);
    final made = _Fixture('CompleteSpared');
    await expectCompleteChecks([made.obligation(requiresTheorem: true)]);
    _recordPreparing(made.name, const Duration(hours: 1).inMicroseconds);
    final spared = _Fixture('CompleteSpared');
    final outcome = (await expectCompleteChecks([spared.obligation()])).single;
    expect(outcome.method, ValidationMethod.exhaustive);
    expect(outcome.passed, isTrue);
    expect(outcome.reason, contains('preparing'));
    expect(spared.preparations, 0);
    expect(spared.visited.toSet(), hasLength(64));
  });

  test('a rejected theorem fails and is not enumerated instead', () async {
    if (!lean) {
      markTestSkipped('Lean (lake) executable not found.');
      return;
    }
    final wrong = _Fixture('CompleteWrong');
    final outcome = (await checkCompletely(
            [wrong.obligation(operator: '|||', requiresTheorem: true)]))
        .single;
    expect(outcome.method, ValidationMethod.proof);
    expect(outcome.passed, isFalse);
    expect(outcome.output, isNotEmpty);
    expect(wrong.visited.toSet().length, lessThan(64));
    // A test's rejection is not remembered, so it is asked again.
    expect((await wrong.checks(operator: '|||')).recorded, [null]);
    await expectLater(
        expectCompleteChecks([
          _Fixture('CompleteWrong')
              .obligation(operator: '|||', requiresTheorem: true)
        ]),
        throwsA(isA<TestFailure>()));

    // A rejection that is on record is reported, though the cases pass.
    await (await wrong.checks(operator: '|||')).each();
    _recordPreparing('CompleteWrong', 0);
    final known = _Fixture('CompleteWrong');
    final recorded =
        (await checkCompletely([known.obligation(operator: '|||')])).single;
    expect(recorded.method, ValidationMethod.proof);
    expect(recorded.passed, isFalse);
    expect(recorded.reused, isTrue);
    expect(known.visited.toSet().length, lessThan(64));
  });
}
