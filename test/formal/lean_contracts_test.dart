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

/// Keeps a total of what it is given, by whatever adds.
class _Total extends Module {
  _Total(Logic clk, Logic x, _Summer Function(Logic a, Logic b) summer)
      : super(name: 'total', definitionName: 'ContractTotal') {
    clk = addInput('clk', clk);
    x = addInput('x', x, width: x.width);
    final total = Logic(name: 'total', width: x.width);
    total <= flop(clk, summer(total, x).sum.getRange(0, x.width));
    addOutput('total', width: x.width) <= total;
  }
}

/// Inverts twice, through a signal called after where it was placed.
class _Placed extends Module {
  _Placed(Logic a, {required super.name})
      : super(definitionName: 'ContractPlaced') {
    a = addInput('a', a, width: a.width);
    addOutput('y', width: a.width) <= ~(~a).named('${name}_inverted');
  }
}

class _TwoPlaced extends Module {
  _TwoPlaced(Logic a) : super(name: 'two', definitionName: 'ContractTwo') {
    a = addInput('a', a, width: a.width);
    addOutput('y', width: a.width) <=
        _Placed(_Placed(a, name: 'first').output('y'), name: 'second')
            .output('y');
  }
}

/// Gives what it was given, a cycle later.
abstract class _Delay extends Module {
  late final Logic clk;
  late final Logic d;
  Logic get q => output('q');

  _Delay(Logic clk, Logic d, {required String definitionName})
      : super(
            name: definitionName.toLowerCase(),
            definitionName: definitionName) {
    this.clk = addInput('clk', clk);
    this.d = addInput('d', d, width: d.width);
    addOutput('q', width: d.width);
  }
}

class _PlainDelay extends _Delay {
  _PlainDelay(super.clk, super.d) : super(definitionName: 'ContractDelay') {
    q <= flop(clk, d);
  }
}

class _SequentialDelay extends _Delay {
  _SequentialDelay(super.clk, super.d)
      : super(definitionName: 'ContractSequentialDelay') {
    Sequential(clk, [q < d]);
  }
}

/// Holds the opposite of what it was given.
class _InvertedDelay extends _Delay {
  _InvertedDelay(super.clk, super.d)
      : super(definitionName: 'ContractInvertedDelay') {
    final held = Logic(name: 'held', width: d.width)..gets(flop(clk, ~d));
    q <= ~held;
  }
}

/// A cycle late.
class _SlowDelay extends _Delay {
  _SlowDelay(super.clk, super.d) : super(definitionName: 'ContractSlowDelay') {
    final first = Logic(name: 'first', width: d.width)..gets(flop(clk, d));
    q <= flop(clk, first);
  }
}

/// Not registered at all.
class _NoDelay extends _Delay {
  _NoDelay(super.clk, super.d) : super(definitionName: 'ContractNoDelay') {
    q <= d;
  }
}

/// Two delays one after the other, and a count of the cycles.
class _Line extends Module {
  _Line(Logic clk, Logic d, _Delay Function(Logic clk, Logic d) delay)
      : super(name: 'line', definitionName: 'ContractLine') {
    clk = addInput('clk', clk);
    d = addInput('d', d, width: d.width);
    final count = Logic(name: 'count', width: 2);
    count <= flop(clk, count + 1);
    addOutput('q', width: d.width) <= delay(clk, delay(clk, d).q).q;
    addOutput('count', width: 2) <= count;
  }
}

/// A delay behaves as the plain one. The one that holds the opposite has
/// the plain one's state when what it holds is turned back.
final _delays = LeanContract.reference('Delays',
    appliesTo: (module) => module is _Delay,
    reference: (module) =>
        _PlainDelay(Logic(), Logic(width: module.outputs['q']!.width)),
    stateMap: (module) =>
        module is _InvertedDelay ? '{ q := ~~~s.held }' : '{ q := s.q }');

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

class _NestedMean extends Module {
  _NestedMean(
      Logic clk, Logic a, Logic b, _Summer Function(Logic a, Logic b) summer)
      : super(definitionName: 'ContractNestedMean') {
    clk = addInput('clk', clk);
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    final mean = _Mean(a, b, summer);
    final placed = _Placed(mean.output('mean'), name: 'result_passthrough');
    addOutput('mean', width: a.width) <= flop(clk, placed.output('y'));
    addOutput('odd') <= mean.output('odd');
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
  return (
    hardware: hardware,
    fromContracts: await hardware.abstracted([_adds])
  );
}

/// What the mean is, of the model named [top].
String _claim(String top, String tactic) => '''
theorem ${top}_correct (a b : BitVec $_width) :
    ($top a b).mean = BitVec.extractLsb' 1 $_width (addWide a b) ∧
    ($top a b).odd = BitVec.extractLsb' 0 1 (a ^^^ b) := by
  $tactic
''';

/// The checks that the mean with [summer] is what [_claim] says, proved
/// from the contract.
Future<LeanChecks> _checks(
    _Summer Function(Logic a, Logic b) summer, String name) async {
  final models = await _models(summer, name);
  final model = models.fromContracts;
  return LeanChecks()
    ..add(model, _claim(model.topName, model.bvDecideTactic()),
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
    await closeLeanSession();
    ResultStore.rootOverride = null;
    records.deleteSync(recursive: true);
    await Simulator.reset();
  });

  // Neither written terms nor reference-state maps may specialize the
  // inferred width to the seed when a child is replaced.
  test('inferred symbolic widths survive written and reference contracts',
      () async {
    final placed = _TwoPlaced(Logic(width: 65));
    await placed.build();
    final hardware =
        LeanModel(placed, synthesizer: LeanSynthesizer(genericWidths: true));
    final abstracted = await hardware.abstracted([
      LeanContract('SymbolicIdentity',
          appliesTo: (m) => m is _Placed,
          outputs: (_) => {'y': 'a'},
          proof: 'simp')
    ]);
    final checks = LeanChecks()..addContractChecks(abstracted);

    final line = _Line(Logic(), Logic(width: 65), _InvertedDelay.new);
    await line.build();
    final stateful =
        LeanModel(line, synthesizer: LeanSynthesizer(genericWidths: true));
    final reference = await stateful.abstracted([
      LeanContract.reference('SymbolicDelay',
          appliesTo: _delays.appliesTo,
          reference: _delays.reference!,
          stateMap: _delays.stateMap,
          proof: 'simp <;> rfl')
    ]);
    checks.addContractChecks(reference);
    await checks.run();
  });

  // Both rails remain symbolic, including X and Z, across combinational
  // cuts and reference-state mappings.
  test('four-state written and reference contracts preserve symbolic rails',
      () async {
    final two = _TwoPlaced(Logic(width: 65));
    await two.build();
    final hardware = LeanModel(two,
        synthesizer: LeanSynthesizer(fourState: true, genericWidths: true));
    final abstracted = await hardware.abstracted([
      LeanContract('FourStateInversion',
          appliesTo: (m) => m is _Placed,
          outputs: (_) => {'y': 'Rohd.LV.not (Rohd.LV.not a)'},
          proof: 'simp')
    ]);
    final line = _Line(Logic(), Logic(width: 65), _PlainDelay.new);
    await line.build();
    final stateful = LeanModel(line,
        synthesizer: LeanSynthesizer(fourState: true, genericWidths: true));
    final reference = await stateful.abstracted([
      LeanContract.reference('FourStateDelay',
          appliesTo: (m) => m is _Delay,
          reference: (m) =>
              _SequentialDelay(Logic(), Logic(width: m.outputs['q']!.width)),
          proof: 'simp <;> rfl')
    ]);
    final checks = LeanChecks();
    for (final (name, model) in [
      ('FourStateInversion', abstracted),
      ('FourStateDelay', reference)
    ]) {
      final closed = model.abstracts!;
      checks.add(
          closed,
          '${model.linkCheck}\n'
          '#kernel_checked ${closed.topName}_is_${model.topName}',
          others: [model]);
      for (final obligation in model.contractObligations) {
        checks.add(
            obligation.model,
            '${obligation.body}\n'
            '#kernel_checked ${obligation.model.topName}_meets_$name',
            others: obligation.others);
      }
    }
    await checks.run();
  });

  // Double NOT normalizes Z to X: the two-state identity must not leak into
  // a four-state contract, even though its ordinary binary samples agree.
  test('four-state contracts reject the false double-inversion identity',
      () async {
    final two = _TwoPlaced(Logic());
    await two.build();
    final model = LeanModel(two, synthesizer: LeanSynthesizer(fourState: true));
    final abstracted = await model.abstracted([
      LeanContract('FalseFourStateIdentity',
          appliesTo: (m) => m is _Placed, outputs: (_) => {'y': 'a'})
    ]);
    final result = await (LeanChecks()..addContractChecks(abstracted)).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0),
        reason: 'Four-state Z cannot be equated to its normalized X value.');
    expect(result.output, contains('counterexample'));
  });

  test('a model from contracts does not depend on what meets them', () async {
    final native = await _models(_NativeSum.new, 'Mean');
    final carrySave = await _models(_CarrySaveSum.new, 'Mean');
    expect(native.hardware.topDefinition.contentHash,
        isNot(carrySave.hardware.topDefinition.contentHash));
    expect(native.fromContracts.topDefinition.inner,
        carrySave.fromContracts.topDefinition.inner);

    final model = native.fromContracts;
    expect(model.opened.single.module, isA<_NativeSum>());
    // In place of what adds is a definition written from the contract,
    // and no definition of what adds is part of the model.
    final written = model.definitions.first;
    expect(model.definitions, [written, model.topDefinition]);
    expect(written.name, 'Adds_Contract_${written.contentHash}');
    expect(written.inner, contains('{ sum := addWide a b }'));
    expect(written.libraryImports, contains('Rohd.Spec.Arith'));
    expect(model.topDefinition.inner,
        contains('let opened0 := ${written.name} a b'));
  });

  test('a definition is named alike under every top', () async {
    // Beside another definition of its name, a module is given a name of
    // its own for the design, which is no part of what it is.
    final alone = await _models(_NativeSum.new, 'Mean');
    final child = alone.hardware.definitions.first;
    expect(child.name, 'ContractNativeSum_${child.contentHash}');
  });

  test('with plain names, the same hardware placed twice is one definition',
      () async {
    final two = _TwoPlaced(Logic(width: _width));
    await two.build();
    expect(LeanModel(two).definitions, hasLength(3));
    final plain =
        LeanModel(two, synthesizer: LeanSynthesizer(plainLocals: true));
    expect(plain.definitions, hasLength(2));
    expect(plain.definitions.first.inner, contains('let t := ~~~a'));
    expect(plain.definitions.first.inner, isNot(contains('first_inverted')));
  });

  test('what a contract cannot stand for is refused', () async {
    Future<LeanModel> mean(_Summer Function(Logic a, Logic b) summer) async {
      final module = _Mean(Logic(width: _width), Logic(width: _width), summer);
      await module.build();
      return LeanModel(module);
    }

    Matcher refused(String because) => throwsA(isA<LeanSynthesisException>()
        .having((e) => e.message, 'message', contains(because)));

    // Terms say what outputs are of inputs, which is not so with state.
    final plain = _Line(Logic(), Logic(width: _width), _PlainDelay.new);
    await plain.build();
    final wire = LeanContract('Wire',
        appliesTo: (module) => module is _Delay,
        outputs: (module) => {'q': 'd'});
    await expectLater(
        LeanModel(plain).abstracted([wire]), refused('it has state'));

    final silent = LeanContract('Silent',
        appliesTo: (module) => module is _Summer, outputs: (module) => {});
    await expectLater((await mean(_NativeSum.new)).abstracted([silent]),
        refused('does not say what sum'));

    final narrow = LeanContract.reference('Narrow',
        appliesTo: (module) => module is _Summer,
        reference: (module) => _NativeSum(Logic(width: 2), Logic(width: 2)));
    await expectLater((await mean(_NativeSum.new)).abstracted([narrow]),
        refused('has other ports'));

    // What a module behaves as has state if it has, and each output
    // depends within a cycle on the inputs that its own does.
    final line = _Line(Logic(), Logic(width: _width), _NoDelay.new);
    await line.build();
    await expectLater(LeanModel(line).abstracted([_delays]),
        refused('one has state and the other has none'));
  });

  test('a module with state is replaced by what it behaves as', () async {
    final line = _Line(Logic(), Logic(width: _width), _InvertedDelay.new);
    await line.build();
    final hardware = LeanModel(line, name: 'Line');
    final model = await hardware.abstracted([_delays]);
    final reference = model.opened.first.reference!;
    expect(model.opened, hasLength(2));
    expect(model.definitions, [reference.topDefinition, model.topDefinition]);
    // Its state is that of what it behaves as, under a name for its place.
    final first = line.subModules.whereType<_Delay>().first;
    expect(model.instanceNameOf(first), startsWith('opened'));
    expect(
        model.topDefinition.inner,
        contains('  ${model.instanceNameOf(first)} : '
            '${reference.topName}.State'));
    expect(hardware.instanceNameOf(first), 'contractinverteddelay');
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

    test('a nested replacement reuses the parent claim but checks its leaf',
        () async {
      if (findLake() == null) {
        return;
      }
      Future<LeanModel> model(_Summer Function(Logic, Logic) summer) async {
        final dut = _NestedMean(
            Logic(), Logic(width: _width), Logic(width: _width), summer);
        await dut.build();
        return LeanModel(dut, name: 'NestedMean');
      }

      Future<LeanChecks> checks(LeanModel hardware) async {
        final opened = await hardware.abstracted([_adds], recursive: true);
        expect(opened.opened.single.module, isA<_Summer>());
        expect(hardware.top.subModules,
            isNot(contains(opened.opened.single.module)));
        final t = opened.topName;
        return LeanChecks()
          ..add(
              opened,
              '''
theorem ${t}_nextMean (s : $t.State) (clk : BitVec 1) (a b : BitVec $_width) :
    ($t.out ($t.step s clk a b) clk a b).mean =
      BitVec.extractLsb' 1 $_width (addWide a b) ∧
    ($t.out s clk a b).odd = BitVec.extractLsb' 0 1 (a ^^^ b) := by
  ${opened.bvDecideTactic()}
''',
              suffix: 'Claim')
          ..addContractChecks(opened);
      }

      final native = await model(_NativeSum.new);
      expect((await native.abstracted([_adds])).opened, isEmpty);
      final first = await (await checks(native)).each();
      expect(first.map((outcome) => outcome.passed), everyElement(isTrue),
          reason: first.map((outcome) => outcome.output).join('\n'));

      final carrySave = await model(_CarrySaveSum.new);
      expect(carrySave.topDefinition.contentHash,
          isNot(native.topDefinition.contentHash));
      final second = await (await checks(carrySave)).each();
      expect(second.map((outcome) => outcome.passed), everyElement(isTrue),
          reason: second.map((outcome) => outcome.output).join('\n'));
      expect({
        for (final outcome in second) outcome.name: outcome.reused,
      }, {
        'NestedMean_FromContracts_Claim': true,
        'NestedMean_Link': false,
        'ContractCarrySaveSum_Meets_Adds': false,
      });

      final wrong = await (await checks(await model(_WrongSum.new))).each();
      expect({
        for (final outcome in wrong) outcome.name: outcome.passed,
      }, {
        'NestedMean_FromContracts_Claim': true,
        'NestedMean_Link': true,
        'ContractWrongSum_Meets_Adds': false,
      });
      expect(wrong.last.output, contains('counterexample'));
    });

    /// The checks that the total with [summer] grows by what it is given.
    Future<LeanChecks> totalChecks(
        _Summer Function(Logic a, Logic b) summer) async {
      final module = _Total(Logic(), Logic(width: _width), summer);
      await module.build();
      final model = await LeanModel(module, name: 'Total').abstracted([_adds]);
      final t = model.topName;
      return LeanChecks()
        ..add(
            model,
            '''
theorem ${t}_grows (s : $t.State) (clk : BitVec 1) (x : BitVec $_width) :
    ($t.step s clk x).total = s.total + x := by
  ${model.bvDecideTactic()}
''',
            suffix: 'Claim')
        ..addContractChecks(model);
    }

    test('a module with state is proved from the contract of what adds',
        () async {
      if (findLake() == null) {
        return;
      }
      final first = await (await totalChecks(_NativeSum.new)).each();
      expect(first.map((outcome) => outcome.passed), everyElement(isTrue),
          reason: first.map((outcome) => outcome.output).join());
      final second = await (await totalChecks(_CarrySaveSum.new)).each();
      expect({
        for (final outcome in second) outcome.name: outcome.reused
      }, {
        'Total_FromContracts_Claim': true,
        'Total_Link': false,
        'ContractCarrySaveSum_Meets_Adds': false,
      });
      expect(second.map((outcome) => outcome.passed), everyElement(isTrue));
    });

    /// The checks that what goes into the line with [delay] comes out two
    /// cycles later.
    Future<LeanChecks> lineChecks(
        _Delay Function(Logic clk, Logic d) delay) async {
      final module = _Line(Logic(), Logic(width: _width), delay);
      await module.build();
      final model = await LeanModel(module, name: 'Line').abstracted([_delays]);
      final t = model.topName;
      return LeanChecks()
        ..add(
            model,
            '''
theorem ${t}_latency (s : $t.State) (c0 c1 c2 : BitVec 1)
    (d0 d1 d2 : BitVec $_width) :
    ($t.out ($t.step ($t.step s c0 d0) c1 d1) c2 d2).q = d0 := by
  ${model.bvDecideTactic()}
''',
            suffix: 'Claim')
        ..addContractChecks(model);
    }

    test('modules with state are replaced by what they behave as', () async {
      if (findLake() == null) {
        return;
      }
      // The plain delay is what a delay behaves as, so there is nothing
      // to show of it.
      final plain = await (await lineChecks(_PlainDelay.new)).each();
      expect({
        for (final outcome in plain) outcome.name: outcome.passed
      }, {
        'Line_FromContracts_Claim': true,
        'Line_Link': true,
      });

      // One that holds its state otherwise behaves as it, from the states
      // that correspond.
      final inverted = await (await lineChecks(_InvertedDelay.new)).each();
      expect({
        for (final outcome in inverted) outcome.name: outcome.reused
      }, {
        'Line_FromContracts_Claim': true,
        'Line_Link': false,
        'ContractInvertedDelay_Meets_Delays': false,
      });
      expect(inverted.map((outcome) => outcome.passed), everyElement(isTrue));
    });

    test('a module that is a cycle late does not meet its contract', () async {
      if (findLake() == null) {
        return;
      }
      final outcomes = await (await lineChecks(_SlowDelay.new)).each();
      expect({
        for (final outcome in outcomes) outcome.name: outcome.passed
      }, {
        'Line_FromContracts_Claim': true,
        'Line_Link': true,
        'ContractSlowDelay_Meets_Delays': false,
      });
    });
  });
}
