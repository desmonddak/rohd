// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_parameter_space_test.dart
// Gate regions, symbolic bindings, and complete finite-region checks.
//
// 2026 December 1
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'dart:io';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/result_store.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

enum _Gate { bitwise, add, shift, parity, indexing, wiring }

typedef _Configuration = ({_Gate gate, int width, int amountWidth});

_Configuration _at(_Gate gate, int width, {int amountWidth = 1}) =>
    (gate: gate, width: width, amountWidth: amountWidth);

const _theorems = {
  _Gate.bitwise: [
    'Rohd.Spec.not_bit',
    'Rohd.Spec.and_bit',
    'Rohd.Spec.or_bit',
    'Rohd.Spec.xor_bit',
  ],
  _Gate.add: ['Rohd.Spec.add_toNat', 'Rohd.Spec.carry_iff'],
  _Gate.shift: [
    'Rohd.Spec.shiftLeft_toNat',
    'Rohd.Spec.shiftRight_toNat',
    'Rohd.Spec.arithmeticShiftRight_toInt',
  ],
  _Gate.parity: ['ParameterGate_parity_parity'],
  _Gate.indexing: ['ParameterGate_indexing_indexes'],
};

Future<LeanModel> _model(_Configuration configuration,
        {bool broken = false, String prefix = 'ParameterGate'}) =>
    leanDutModel('${prefix}_${configuration.gate.name}', {
      'a': configuration.width,
      if (configuration.gate == _Gate.shift)
        's': configuration.amountWidth
      else if (configuration.gate == _Gate.indexing)
        'i': configuration.amountWidth
      else if (configuration.gate == _Gate.bitwise ||
          configuration.gate == _Gate.add)
        'b': configuration.width,
    }, (i) {
      final a = i['a']!;
      switch (configuration.gate) {
        case _Gate.bitwise:
          final b = i['b']!;
          return {
            'inverted': ~a,
            'conjunction': broken ? a | b : a & b,
            'disjunction': a | b,
            'exclusive': a ^ b,
          };
        case _Gate.add:
          final adder = Add(a, i['b']);
          return {'sum': adder.sum, 'carry': adder.carry};
        case _Gate.shift:
          final s = i['s']!;
          return {
            'left': LShift(a, s).out,
            'right': RShift(a, s).out,
            'arithmetic': ARShift(a, s).out,
          };
        case _Gate.parity:
          return {'parity': a.xor()};
        case _Gate.indexing:
          return {'indexed': a[i['i']!]};
        case _Gate.wiring:
          throw ArgumentError('Wiring has no symbolic binding.');
      }
    }, synthesizer: LeanSynthesizer(genericWidths: true, plainLocals: true));

LeanChecks _checks(LeanModel model, _Gate gate) {
  final t = model.topName;
  final statement = switch (gate) {
    _Gate.bitwise => '''
theorem ${t}_bits {w : Nat} (a b : BitVec w) (i : Nat) (h : i < w) :
    ($t a b).inverted.getLsbD i = !a.getLsbD i ∧
    ($t a b).conjunction.getLsbD i = (a.getLsbD i && b.getLsbD i) ∧
    ($t a b).disjunction.getLsbD i = (a.getLsbD i || b.getLsbD i) ∧
    ($t a b).exclusive.getLsbD i = (a.getLsbD i ^^ b.getLsbD i) :=
  ⟨Spec.not_bit a h, Spec.and_bit a b i, Spec.or_bit a b i, Spec.xor_bit a b i⟩
#kernel_checked ${t}_bits
''',
    _Gate.add => '''
theorem ${t}_adds {w : Nat} (a b : BitVec w) :
    ($t a b).sum.toNat = (a.toNat + b.toNat) % 2 ^ w ∧
    (($t a b).carry = 1#1 ↔ 2 ^ w ≤ a.toNat + b.toNat) :=
  ⟨Spec.add_toNat a b, Spec.carry_iff a b⟩
#kernel_checked ${t}_adds
''',
    _Gate.shift => '''
theorem ${t}_shifts {w m : Nat} (a : BitVec w) (s : BitVec m) :
    ($t a s).left.toNat = a.toNat * 2 ^ s.toNat % 2 ^ w ∧
    ($t a s).right.toNat = a.toNat / 2 ^ s.toNat ∧
    ($t a s).arithmetic.toInt = a.toInt >>> s.toNat :=
  ⟨Spec.shiftLeft_toNat a s, Spec.shiftRight_toNat a s,
    Spec.arithmeticShiftRight_toInt a s⟩
#kernel_checked ${t}_shifts
''',
    _Gate.parity => '''
theorem ${t}_parity {w : Nat} (a : BitVec w) :
    ($t a).parity = BitVec.ofBool (Spec.parity a) := by rfl
#kernel_checked ${t}_parity
''',
    _Gate.indexing => '''
theorem ${t}_indexes {w m : Nat} (a : BitVec w) (i : BitVec m) :
    ($t a i).indexed = BitVec.ofBool (a.getLsbD i.toNat) := by rfl
#kernel_checked ${t}_indexes
''',
    _Gate.wiring => throw ArgumentError('Wiring has no symbolic binding.'),
  };
  return LeanChecks()
    ..add(model, statement, imports: const ['Rohd.Spec.Gates']);
}

Future<LeanChecks> _binding(_Configuration configuration) async =>
    _checks(await _model(configuration), configuration.gate);

bool _legal(_Configuration c) =>
    c.width >= 0 &&
    c.amountWidth > 0 &&
    (c.gate == _Gate.shift || c.gate == _Gate.indexing || c.amountWidth == 1);

final _space =
    ParameterSpace<_Configuration>('ROHD gate pilot', parameters: const [
  ComponentParameter('gate', 'bitwise, add, shift, parity, index, wiring',
      ParameterCoverage.enumerated),
  ComponentParameter(
      'width', 'nonnegative; zero is a gap', ParameterCoverage.symbolic),
  ComponentParameter('amountWidth', 'positive shift/index widths; otherwise 1',
      ParameterCoverage.symbolic),
], regions: [
  for (final gate in _theorems.keys)
    ParameterRegion.proved(gate.name,
        contains: (c) => _legal(c) && c.width > 0 && c.gate == gate,
        theorems: _theorems[gate]!,
        binding: _binding),
  ParameterRegion.gap('wiring',
      contains: (c) => _legal(c) && c.width > 0 && c.gate == _Gate.wiring,
      gap: 'Slicing, concatenation and replication need bindings '
          'for their dependent result widths.'),
  ParameterRegion.gap('no bits',
      contains: (c) => _legal(c) && c.width == 0,
      gap: 'The translator does not model zero-width signals.'),
]);

void main() {
  late Directory records;

  setUpAll(() {
    records = Directory.systemTemp.createTempSync('rohd_parameter_space_');
    ResultStore.rootOverride = records;
    preferProofOverride = false;
  });
  tearDown(Simulator.reset);
  tearDownAll(() async {
    await closeLeanSession();
    ResultStore.rootOverride = null;
    preferProofOverride = null;
    records.deleteSync(recursive: true);
  });

  // Widths cross both native-integer boundaries, with independent shift buses.
  test('each proved region has one binding across its symbolic axes', () async {
    for (final gate in _theorems.keys) {
      final structures = <String>{};
      for (final width in [1, 2, 8, 63, 64, 65, 200]) {
        for (final amountWidth in gate == _Gate.shift || gate == _Gate.indexing
            ? [1, 3, 65, 200]
            : [1]) {
          structures.add(await _space
              .structureOf(_at(gate, width, amountWidth: amountWidth)));
          await Simulator.reset();
        }
      }
      expect(structures, hasLength(1), reason: gate.name);
    }
  });

  // A theorem, not the sweep above, establishes all-width behavior.
  test('all-width gate bindings are kernel checked and reused', () async {
    for (final gate in _theorems.keys) {
      final first = await _space.certify(_at(gate, 2));
      if (first == null) {
        return;
      }
      expect(first.covered, isTrue, reason: first.gap);
      final wide = await _space.certify(_at(gate, 200,
          amountWidth: gate == _Gate.shift || gate == _Gate.indexing ? 65 : 1));
      expect(wide!.covered, isTrue, reason: wide.gap);
      expect(wide.reused, isTrue);
    }
  });

  // The new symbolic models must still agree with ROHD and emitted RTL,
  // including indices outside the operand and values beyond native integers.
  test('symbolic parity and indexing agree with ROHD and SystemVerilog',
      () async {
    final checks = LeanChecks();
    for (final gate in [_Gate.parity, _Gate.indexing]) {
      for (final width in [1, 4, 65, 128]) {
        final model = await _model(
            _at(gate, width, amountWidth: gate == _Gate.indexing ? 8 : 1));
        checks.add(model, model.sampledGuards(random: 24),
            suffix: 'Cosim_W$width');
        expectSystemVerilogAgrees(model);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // The declared theorem names do not excuse an incorrect hardware binding.
  test('a broken gate binding is rejected, not certified', () async {
    final broken = ParameterSpace<_Configuration>('Broken AND',
        parameters: _space.parameters,
        regions: [
          ParameterRegion.proved('bitwise',
              contains: (c) => c.gate == _Gate.bitwise && c.width > 0,
              theorems: _theorems[_Gate.bitwise]!,
              binding: (c) async => _checks(
                  await _model(c, broken: true, prefix: 'BrokenParameterGate'),
                  c.gate)),
        ]);
    final result = await broken.certify(_at(_Gate.bitwise, 2));
    if (result == null) {
      return;
    }
    expect(result.covered, isFalse);
    expect(result.gap, contains('_bits'));
  });

  // Parameter predicates partition the declared space, including its gaps.
  test('gaps, overlaps and configurations outside the space are explicit',
      () async {
    for (final gate in _Gate.values) {
      for (final width in [0, 1, 2, 65, 1000]) {
        expect(_space.regionOf(_at(gate, width)), isNotNull);
      }
    }
    for (final c in [_at(_Gate.wiring, 8), _at(_Gate.add, 0)]) {
      final result = await _space.certify(c);
      expect(result!.covered, isFalse);
      expect(result.gap, isNotEmpty);
      await expectLater(_space.structureOf(c), throwsArgumentError);
    }
    expect(_space.regionOf(_at(_Gate.add, -1)), isNull);
    expect(_space.regionOf(_at(_Gate.shift, 8, amountWidth: 0)), isNull);
    await expectLater(_space.certify(_at(_Gate.add, -1)), throwsArgumentError);
    final overlapping = ParameterSpace<_Configuration>('Overlapping',
        parameters: _space.parameters,
        regions: [_space.regions.first, _space.regions.first]);
    expect(() => overlapping.regionOf(_at(_Gate.bitwise, 1)), throwsStateError);
  });

  // No checks at all must not become an affirmative certificate.
  test('a declared proof requires nonempty theorems and binding checks',
      () async {
    for (final theorems in [
      <String>[],
      ['Rohd.Spec.and_bit']
    ]) {
      final empty =
          ParameterSpace<int>('Empty', parameters: const [], regions: [
        ParameterRegion.proved('all',
            contains: (_) => true,
            theorems: theorems,
            binding: (_) async => LeanChecks()),
      ]);
      await expectLater(empty.certify(1), throwsStateError);
    }
  });

  // Every operand pair still matters at a large width; only the proof can
  // discharge this domain within the budget.
  test('an intractable input domain selects the all-width proof', () async {
    final model =
        await _model(_at(_Gate.add, 200), prefix: 'LargeParameterGate');
    final mask = (BigInt.one << 200) - BigInt.one;
    final result = (await expectCompleteChecks([
      CompleteObligation('LargeParameterAdd_W200',
          cases: BigInt.one << 400,
          check: (index) {
            final a = index & mask;
            final b = index >> 200;
            model
              ..driveInput('a', LogicValue.ofBigInt(a, 200))
              ..driveInput('b', LogicValue.ofBigInt(b, 200));
            expect(model.top.output('sum').value.toBigInt(), (a + b) & mask);
            expect(model.top.output('carry').value.toInt(),
                (a + b > mask) ? 1 : 0);
          },
          proof: () => _checks(model, _Gate.add)),
    ]))
        .single;
    expect(result.method, ValidationMethod.proof);
    expect(result.passed, isTrue);
    expect(result.exhaustiveEstimate,
        greaterThan(BigInt.from(const Duration(seconds: 20).inMicroseconds)));
  });

  // This domain is all configurations at widths 1 and 2, and all their
  // operand pairs: 4 + 16 cases, not a sample standing for unbounded widths.
  test('a finite width region can choose enumeration or the symbolic proof',
      () async {
    final models = [
      for (final width in [1, 2])
        await _model(_at(_Gate.bitwise, width), prefix: 'FiniteParameterGate'),
    ];
    expect(
        models.map((m) => m.topDefinition.contentHash).toSet(), hasLength(1));
    final visited = <BigInt>{};
    final obligation = CompleteObligation('FiniteParameterBitwise_W1_W2',
        cases: BigInt.from(20),
        check: (index) {
          visited.add(index);
          final narrow = index < BigInt.from(4);
          final width = narrow ? 1 : 2;
          final pair = narrow ? index : index - BigInt.from(4);
          final mask = (BigInt.one << width) - BigInt.one;
          final a = pair & mask;
          final b = pair >> width;
          final model = models[narrow ? 0 : 1];
          final dut = model.top;
          model
            ..driveInput('a', LogicValue.ofBigInt(a, width))
            ..driveInput('b', LogicValue.ofBigInt(b, width));
          expect(dut.output('inverted').value.toBigInt(), mask ^ a);
          expect(dut.output('conjunction').value.toBigInt(), a & b);
          expect(dut.output('disjunction').value.toBigInt(), a | b);
          expect(dut.output('exclusive').value.toBigInt(), a ^ b);
        },
        proof: () => _checks(models.first, _Gate.bitwise));
    final small = (await expectCompleteChecks([obligation])).single;
    expect(small.method, ValidationMethod.exhaustive);
    expect(visited, hasLength(20));

    // Both routes discharge exactly that finite obligation. Forcing the
    // second also verifies the theorem that a fresh small run deferred.
    preferProofOverride = true;
    final proved = (await expectCompleteChecks([obligation])).single;
    expect(proved.method, ValidationMethod.proof);
    expect(proved.passed, isTrue);
  });
}
