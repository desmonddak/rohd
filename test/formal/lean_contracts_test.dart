// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_contracts_test.dart
// Tests of proving a module from the contracts of its submodules.
//
// 2026 November 28
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'dart:io';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/result_store.dart';
import 'package:test/test.dart';

/// Something that adds, however it does it.
abstract class _Summer extends Module {
  late final Logic a;
  late final Logic b;
  Logic get sum => output('sum');

  _Summer(Logic a, Logic b, {required String definitionName})
      : super(
            name: definitionName.toLowerCase(),
            definitionName: definitionName) {
    this.a = addInput('a', a, width: a.width);
    this.b = addInput('b', b, width: b.width);
    addOutput('sum', width: a.width + 1);
  }
}

class _NativeSum extends _Summer {
  _NativeSum(super.a, super.b) : super(definitionName: 'ContractNativeSum') {
    sum <= a.zeroExtend(a.width + 1) + b.zeroExtend(a.width + 1);
  }
}

/// The bits that differ, and twice the bits that carry.
class _CarrySaveSum extends _Summer {
  _CarrySaveSum(super.a, super.b)
      : super(definitionName: 'ContractCarrySaveSum') {
    final wide = a.width + 1;
    sum <= (a ^ b).zeroExtend(wide) + ((a & b).zeroExtend(wide) << Const(1));
  }
}

/// Not a sum.
class _WrongSum extends _Summer {
  _WrongSum(super.a, super.b) : super(definitionName: 'ContractWrongSum') {
    sum <= (a | b).zeroExtend(a.width + 1);
  }
}

class _Registered extends _Summer {
  _Registered(super.a, super.b, Logic clk)
      : super(definitionName: 'ContractRegisteredSum') {
    clk = addInput('clk', clk);
    sum <= flop(clk, a.zeroExtend(a.width + 1) + b.zeroExtend(a.width + 1));
  }
}

/// The mean of two numbers and whether they are of different parity, by
/// whatever adds them.
class _Mean extends Module {
  _Mean(Logic a, Logic b, _Summer Function(Logic a, Logic b) summer)
      : super(name: 'mean', definitionName: 'ContractMean') {
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    final sum = summer(a, b).sum;
    addOutput('mean', width: a.width) <= sum.getRange(1);
    addOutput('odd') <= sum[0];
  }
}

final _adds = LeanContract('Adds',
    appliesTo: (module) => module is _Summer,
    outputs: (module) => {'sum': 'addWide a b'},
    imports: const ['Rohd.Spec.Arith'],
    opens: const ['Rohd.Spec'],
    specifications: const ['addWide']);

const _width = 4;

/// The mean with [summer], as the hardware is and as it is from the
/// contract of what adds.
Future<({LeanModel hardware, LeanModel fromContracts})> _models(
    _Summer Function(Logic a, Logic b) summer, String name) async {
  final module = _Mean(Logic(width: _width), Logic(width: _width), summer);
  await module.build();
  final hardware = LeanModel(module, name: name);
  return (hardware: hardware, fromContracts: hardware.abstracted([_adds]));
}

/// What the mean is, of the model named [top].
String _claim(String top) => '''
theorem ${top}_correct (a b : BitVec $_width) :
    ($top a b).mean = BitVec.extractLsb' 1 $_width (addWide a b) ∧
    ($top a b).odd = BitVec.extractLsb' 0 1 (a ^^^ b) := by
  (try simp only [$top, $top.open, addWide]) <;> bv_decide
''';

/// The checks that the mean with [summer] is what [_claim] says, proved
/// from the contract.
Future<LeanChecks> _checks(
    _Summer Function(Logic a, Logic b) summer, String name) async {
  final models = await _models(summer, name);
  final model = models.fromContracts;
  return LeanChecks()
    ..add(model, _claim(model.topName),
        suffix: 'Claim',
        imports: const ['Rohd.Spec.Arith'],
        opens: const ['Rohd.Spec'])
    ..addContractChecks(model);
}

void main() {
  late Directory records;

  setUp(() {
    records = Directory.systemTemp.createTempSync('rohd_lean_contracts_');
    ResultStore.rootOverride = records;
  });

  tearDown(() async {
    ResultStore.rootOverride = null;
    records.deleteSync(recursive: true);
    await Simulator.reset();
  });

  tearDownAll(closeLeanSession);

  test('a model from contracts does not depend on what meets them', () async {
    final native = await _models(_NativeSum.new, 'Mean');
    final carrySave = await _models(_CarrySaveSum.new, 'Mean');
    expect(native.hardware.topDefinition.contentHash,
        isNot(carrySave.hardware.topDefinition.contentHash));
    expect(native.fromContracts.topDefinition.inner,
        carrySave.fromContracts.topDefinition.inner);

    final model = native.fromContracts;
    expect(model.opened.single.module, isA<_NativeSum>());
    // What adds is a function that the definition takes, and no definition
    // of it is part of the model.
    expect(model.definitions, hasLength(1));
    expect(
        model.topDefinition.inner,
        contains('def Mean_FromContracts.open '
            '(child0 : BitVec 4 → BitVec 4 → Mean_FromContracts.Child0)'));
    expect(model.topDefinition.inner,
        contains('(fun a b => { sum := addWide a b })'));
    expect(model.topDefinition.libraryImports, contains('Rohd.Spec.Arith'));
  });

  test('a definition is named alike under every top', () async {
    // Beside another definition of its name, a module is given a name of
    // its own for the design, which is no part of what it is.
    final alone = await _models(_NativeSum.new, 'Mean');
    final child = alone.hardware.definitions.first;
    expect(child.name, 'ContractNativeSum_${child.contentHash}');
  });

  test('what a contract cannot yet stand for is refused', () async {
    final clk = Logic();
    final registered = _Mean(Logic(width: _width), Logic(width: _width),
        (a, b) => _Registered(a, b, clk));
    await registered.build();
    expect(() => LeanModel(registered).abstracted([_adds]),
        throwsA(isA<LeanSynthesisException>()));

    final module =
        _Mean(Logic(width: _width), Logic(width: _width), _NativeSum.new);
    await module.build();
    final silent = LeanContract('Silent',
        appliesTo: (module) => module is _Summer, outputs: (module) => {});
    expect(
        () => LeanModel(module).abstracted([silent]),
        throwsA(isA<LeanSynthesisException>().having(
            (e) => e.message, 'message', contains('does not say what sum'))));
  });

  group('with Lean', () {
    setUp(() {
      if (findLake() == null) {
        markTestSkipped('Lean (lake) executable not found.');
      }
    });

    test('what is proved from contracts holds of the hardware', () async {
      if (findLake() == null) {
        return;
      }
      final first = await (await _checks(_NativeSum.new, 'Mean')).each();
      expect(first.map((outcome) => outcome.passed), everyElement(isTrue));
      expect(first.map((outcome) => outcome.reused), everyElement(isFalse));

      // With something else that adds, what was proved of the mean is not
      // proved again: only that this adds too, and that this is the mean
      // with it.
      final second = await (await _checks(_CarrySaveSum.new, 'Mean')).each();
      expect(second.map((outcome) => outcome.passed), everyElement(isTrue));
      expect({
        for (final outcome in second) outcome.name: outcome.reused
      }, {
        'Mean_FromContracts_Claim': true,
        'Mean_Link': false,
        'ContractCarrySaveSum_Meets_Adds': false,
      });
    });

    test('a model from contracts agrees with the hardware simulated', () async {
      if (findLake() == null) {
        return;
      }
      final model = (await _models(_CarrySaveSum.new, 'Mean')).fromContracts;
      await (LeanChecks()..add(model, model.exhaustiveGuards())).run();
    });

    test('a submodule that does not meet its contract is found', () async {
      if (findLake() == null) {
        return;
      }
      final outcomes = await (await _checks(_WrongSum.new, 'Mean')).each();
      expect({
        for (final outcome in outcomes) outcome.name: outcome.passed
      }, {
        // The mean is still what it is of anything that adds, and the
        // hardware is still that if what is there adds.
        'Mean_FromContracts_Claim': true,
        'Mean_Link': true,
        'ContractWrongSum_Meets_Adds': false,
      });
    });
  });
}
