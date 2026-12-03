// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_bitwise_regions_test.dart
// Width-independent primitive bindings and unfiltered X/Z backend replay.
//
// 2026 December 3
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

const _w = LeanWidthExpr.parameter('W');

class _Bitwise extends Module {
  late final _Bitwise? child;

  _Bitwise(Logic a, Logic b, {bool nested = false})
      : super(definitionName: nested ? 'BitwiseHarness' : 'BitwiseRegions') {
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    if (nested) {
      child = _Bitwise(a, b);
      for (final port in child!.outputs.entries) {
        addOutput(port.key, width: port.value.width) <= port.value;
      }
    } else {
      child = null;
      addOutput('inverted', width: a.width) <= ~a;
      addOutput('both', width: a.width) <= a & b;
      addOutput('either', width: a.width) <= a | b;
      addOutput('different', width: a.width) <= a ^ b;
      addOutput('twice', width: a.width) <= ~~a;
      addOutput('all') <= a.and();
      addOutput('any') <= a.or();
      addOutput('odd') <= a.xor();
    }
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('a').width
      }, widths: {
        input('a'): _w,
        input('b'): _w
      }, children: {
        if (child != null) child!: {'W': _w}
      });
}

LeanSynthesizer _synthesizer({bool fourState = true}) => LeanSynthesizer(
    fourState: fourState,
    parameterization: (m) => m is _Bitwise ? m.parameters() : null);

String _binding(LeanModel model) {
  final t = model.topName;
  final unfold = model.definitionNames.join(', ');
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  return '''
theorem ${t}_region {W : Nat} : $t.Valid W ↔ 0 < W := by
  simp only [$regions]
  omega
theorem ${t}_binding {W : Nat} (a b : LV W) :
    ($t a b).inverted = LV.not a ∧
    ($t a b).both = LV.and a b ∧
    ($t a b).either = LV.or a b ∧
    ($t a b).different = LV.xor a b ∧
    ($t a b).twice = Spec.normalize a ∧
    ($t a b).all = LV.andR a ∧
    ($t a b).any = LV.orR a ∧
    ($t a b).odd = Spec.lvXorReduce a := by
  simp [$unfold, Spec.lvXorReduce, Spec.parity, Spec.not_not_normalizes]
theorem ${t}_defined {W : Nat} (a b : LV W) :
    ((($t a b).inverted).known = true ↔ a.known = true) ∧
    ((($t a b).both).known = true ↔
      ∀ i, (Spec.BitKnown a i ∧ Spec.BitKnown b i) ∨ Spec.BitZero a i ∨ Spec.BitZero b i) ∧
    ((($t a b).either).known = true ↔
      ∀ i, (Spec.BitKnown a i ∧ Spec.BitKnown b i) ∨ Spec.BitOne a i ∨ Spec.BitOne b i) ∧
    ((($t a b).different).known = true ↔ a.known = true ∧ b.known = true) ∧
    ((($t a b).all).known = true ↔ Spec.HasZero a ∨ a.known = true) ∧
    ((($t a b).any).known = true ↔ Spec.HasOne a ∨ a.known = true) ∧
    ((($t a b).odd).known = true ↔ a.known = true) := by
  rcases ${t}_binding a b with ⟨hn, ha, ho, hx, _, hr, hs, hp⟩
  simp only [hn, ha, ho, hx, hr, hs, hp, Spec.not_defined_iff,
    Spec.and_defined_iff, Spec.or_defined_iff, Spec.xor_defined_iff,
    Spec.andR_defined_iff, Spec.orR_defined_iff, Spec.xorR_defined_iff, and_self]
#kernel_checked ${t}_region
#kernel_checked ${t}_binding
#kernel_checked ${t}_defined
#kernel_checked Spec.not_bit_known
#kernel_checked Spec.not_bit_one
#kernel_checked Spec.and_bit_known
#kernel_checked Spec.and_bit_one
#kernel_checked Spec.or_bit_known
#kernel_checked Spec.or_bit_one
#kernel_checked Spec.xor_bit_known
#kernel_checked Spec.xor_bit_one
#kernel_checked Spec.bitwise_no_z
#kernel_checked Spec.xor_zero_normalizes
#kernel_checked Spec.and_zero
#kernel_checked Spec.or_ones
#kernel_checked Spec.andR_zero_iff
#kernel_checked Spec.andR_one_iff
#kernel_checked Spec.orR_zero_iff
#kernel_checked Spec.orR_one_iff
#kernel_checked Spec.andR_unknown
#kernel_checked Spec.orR_unknown
#kernel_checked Spec.xorR_unknown
#kernel_checked Spec.xorR_ofBV
#guard LV.andR (LV.ofBV 0#0) = LV.ofBV 1#1
#guard LV.orR (LV.ofBV 0#0) = LV.ofBV 0#1
#guard Spec.lvXorReduce (LV.ofBV 0#0) = LV.ofBV 0#1
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // All widths and both rails are quantified, rather than enumerated.
  test('primitive definedness and values bind root and nested hardware',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final model = await leanModelOf(
          _Bitwise(Logic(width: 8), Logic(width: 8), nested: nested),
          synthesizer: _synthesizer());
      checks.add(model, _binding(model), imports: const ['Rohd.Spec.Bitwise']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Both singleton and multi-bit seeds must lower to the symbolic fold,
  // including when explicit parameterization is used without genericWidths.
  test('explicit two-state XOR reduction does not freeze its seed width',
      () async {
    final checks = LeanChecks();
    for (final w in [1, 8]) {
      final model = await leanModelOf(
          _Bitwise(Logic(width: w), Logic(width: w), nested: true),
          synthesizer: _synthesizer(fourState: false));
      final t = model.topName;
      checks.add(model, '''
theorem ${t}_parity {W : Nat} (a b : BitVec W) :
    ($t a b).odd = BitVec.ofBool (Spec.parity a) := by
  simp [${model.definitionNames.join(', ')}, Spec.parity]
#kernel_checked ${t}_parity
''', imports: const ['Rohd.Spec.Bitwise']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Exhaust the small dual-rail space, then cross known, X/Z and mixed
  // controlling bits at wide widths. Every output is compared independently.
  test('primitive replay compares raw ROHD RTL and Lean including X and Z',
      () async {
    final checks = LeanChecks();
    for (final w in [1, 2, 8, 65]) {
      final dut = _Bitwise(Logic(width: w), Logic(width: w), nested: true);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      final stimulus = w <= 2
          ? fourStateAssignments({'a': w, 'b': w}).toList()
          : [
              for (final a in [
                for (final bit in [
                  LogicValue.zero,
                  LogicValue.one,
                  LogicValue.x,
                  LogicValue.z
                ])
                  LogicValue.filled(w, bit),
                LogicValue.ofIterable([
                  for (var i = 0; i < w; i++)
                    [
                      LogicValue.zero,
                      LogicValue.one,
                      LogicValue.x,
                      LogicValue.z
                    ][i % 4]
                ])
              ])
                for (final b in [
                  LogicValue.filled(w, LogicValue.zero),
                  LogicValue.filled(w, LogicValue.one),
                  LogicValue.filled(w, LogicValue.x),
                  LogicValue.filled(w, LogicValue.z),
                  ~a
                ])
                  {'a': a, 'b': b}
            ];
      final rtl = systemVerilogFourState(dut, stimulus);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      final rows = StringBuffer();
      const literal = LeanSynthesizer.fourStateLiteral;
      for (final (i, inputs) in stimulus.indexed) {
        inputs.forEach(
            (name, value) => dut.input(name).srcConnection!.put(value));
        expect(
            {for (final p in dut.outputs.entries) p.key: p.value.value}, rtl[i],
            reason: 'W=$w case $i includes every invalid output.');
        rows.writeln('(${literal(inputs['a']!)}, ${literal(inputs['b']!)}, '
            '[${[
          for (final port in [
            'inverted',
            'both',
            'either',
            'different',
            'twice'
          ])
            literal(rtl[i][port]!)
        ].join(', ')}], '
            '[${[
          for (final port in ['all', 'any', 'odd']) literal(rtl[i][port]!)
        ].join(', ')}]),');
      }
      final t = model.topName;
      checks.add(model, '''
def rows : List (LV $w × LV $w × List (LV $w) × List (LV 1)) := [
$rows]
#guard rows.all fun (a, b, wide, flags) =>
  let y := $t (W := $w) a b
  decide ([y.inverted, y.both, y.either, y.different, y.twice] = wide) &&
    decide ([y.all, y.any, y.odd] = flags)
''', imports: const ['Rohd.Spec.Bitwise']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Double negation is not four-state identity: a Z is normalized to X.
  test('a false primitive identity is rejected on actual hardware', () async {
    final model = await leanModelOf(_Bitwise(Logic(), Logic()),
        synthesizer: _synthesizer());
    final t = model.topName;
    await (LeanChecks()..add(model, '''
theorem false_identity (a b : LV 1) : ($t a b).twice = a := by
  simp [${model.unfoldNames.join(', ')}, Spec.not_not_normalizes]
''', imports: const ['Rohd.Spec.Bitwise'])).expectRejected('unsolved goals');
  });
}
