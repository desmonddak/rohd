// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_four_state_shift_power_test.dart
// Symbolic retained-bit shift definedness and exceptional power regions.
//
// 2026 December 2
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

const _w = LeanWidthExpr.parameter('W');
const _s = LeanWidthExpr.parameter('S');

class _ShiftPower extends Module {
  late final _ShiftPower? child;

  _ShiftPower(Logic a, Logic b, Logic amount, {bool nested = false})
      : super(definitionName: nested ? 'ShiftPowerHarness' : 'ShiftPower') {
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    amount = addInput('amount', amount, width: amount.width);
    if (nested) {
      child = _ShiftPower(a, b, amount);
      for (final port in child!.outputs.entries) {
        addOutput(port.key, width: port.value.width) <= port.value;
      }
    } else {
      child = null;
      addOutput('left', width: a.width) <= a << amount;
      addOutput('right', width: a.width) <= a >>> amount;
      addOutput('arithmetic', width: a.width) <= a >> amount;
      addOutput('power', width: a.width) <= a.pow(b);
      addOutput('leftOne', width: a.width) <= a << 1;
      addOutput('rightOne', width: a.width) <= a >>> 1;
      addOutput('arithmeticOne', width: a.width) <= a >> 1;
      addOutput('zeroShift', width: a.width) <= a << 0;
    }
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('a').width,
        'S': input('amount').width
      }, widths: {
        input('a'): _w,
        input('b'): _w,
        input('amount'): _s
      }, children: {
        if (child != null) child!: {'W': _w, 'S': _s}
      });
}

LeanSynthesizer _synthesizer() => LeanSynthesizer(
    fourState: true,
    parameterization: (m) => m is _ShiftPower ? m.parameters() : null);

String _binding(LeanModel model) {
  final t = model.topName;
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final app = '$t a b amount';
  return '''
theorem ${t}_region {W S : Nat} : $t.Valid W S ↔ 0 < W ∧ 0 < S := by
  simp only [$regions] <;> omega

theorem ${t}_binding {W S : Nat} (a b : LV W) (amount : LV S) :
    ($app).left = LV.shl a amount ∧
    ($app).right = LV.shr a amount ∧
    ($app).arithmetic = LV.sar a amount ∧
    ($app).power = Spec.lvPow a b ∧
    ($app).leftOne = LV.shlN a 1 ∧
    ($app).rightOne = LV.shrN a 1 ∧
    ($app).arithmeticOne = LV.sarN a 1 ∧
    ($app).zeroShift = a := by
  simp [${model.unfoldNames.join(', ')}, Spec.lvPow, LV.shlN]

theorem ${t}_defined {W S : Nat} (h : $t.Valid W S)
    (a b : LV W) (amount : LV S) :
    ((($app).left).known = true ↔
      amount.known = true ∧ Spec.ShlRetained a amount.val.toNat) ∧
    ((($app).right).known = true ↔
      amount.known = true ∧ Spec.ShrRetained a amount.val.toNat) ∧
    ((($app).arithmetic).known = true ↔
      amount.known = true ∧ a.inv.msb = false ∧ Spec.ShrRetained a amount.val.toNat) ∧
    ((($app).power).known = true ↔ Spec.CompareKnown a b) := by
  rcases ${t}_binding a b amount with ⟨hl, hr, ha, hp, _⟩
  have hw := (${t}_region.mp h).1
  simpa only [hl, hr, ha, hp] using
    And.intro (Spec.shifts_defined_iff hw a amount).1
      (And.intro (Spec.shifts_defined_iff hw a amount).2.1
        (And.intro (Spec.shifts_defined_iff hw a amount).2.2
          (Spec.power_defined_iff hw a b)))

theorem ${t}_overshift {W S : Nat} (a b : LV W) (amount : LV S)
    (hk : amount.known = true) (hb : W ≤ amount.val.toNat) :
    ($app).left = LV.ofBV 0#W ∧ ($app).right = LV.ofBV 0#W ∧
    ($app).arithmetic = ⟨BitVec.fill W a.val.msb, BitVec.fill W a.inv.msb⟩ := by
  rcases ${t}_binding a b amount with ⟨hl, hr, ha, _⟩
  simpa only [hl, hr, ha] using
    And.intro (Spec.logical_overshift a amount hk hb).1
      (And.intro (Spec.logical_overshift a amount hk hb).2
        (Spec.arithmetic_overshift a amount hk hb))

theorem ${t}_rohd_region {W S : Nat} (h : $t.Valid W S)
    (a b : LV W) (amount : LV S) :
    ($app).arithmetic = Spec.lvSarRohd a amount ↔
      amount.known = false ∨ amount.val.toNat = 0 ∨
      a.inv.msb = false ∨ a.val.msb = false := by
  rw [(${t}_binding a b amount).2.2.1]
  exact Spec.sar_rohd_agrees_iff (${t}_region.mp h).1 a amount

theorem ${t}_power_zero {W S : Nat} (a : BitVec W) (amount : LV S) :
    ($t (LV.ofBV a) (LV.ofBV 0#W) amount).power = LV.ofBV 1#W := by
  rw [(${t}_binding (LV.ofBV a) (LV.ofBV 0#W) amount).2.2.2.1]
  exact Spec.power_zero_exponent _ _ ⟨by simp, by simp⟩ rfl

#kernel_checked ${t}_region
#kernel_checked ${t}_binding
#kernel_checked ${t}_defined
#kernel_checked ${t}_overshift
#kernel_checked ${t}_rohd_region
#kernel_checked ${t}_power_zero
#kernel_checked Spec.shifts_known
#kernel_checked Spec.shifts_unknown
#kernel_checked Spec.shifts_zero
#kernel_checked Spec.shift_amount_regions
#kernel_checked Spec.shift_amount_disjoint
#kernel_checked Spec.all_indices_in_range_iff
#kernel_checked Spec.exists_out_of_range_iff
#kernel_checked Spec.sar_rohd_defined_iff
#kernel_checked Spec.power_normal
#kernel_checked Spec.power_unknown
#kernel_checked Spec.power_toNat
#kernel_checked Spec.power_zero_base
#kernel_checked Spec.power_one_base
#kernel_checked Spec.power_regions
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Payload and amount widths are independent symbolic parameters. Both
  // primitive and nested topologies retain the same quantified contracts.
  test('symbolic shift and power regions bind nested hardware', () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final model = await leanModelOf(
          _ShiftPower(Logic(width: 8), Logic(width: 8), Logic(width: 4),
              nested: nested),
          synthesizer: _synthesizer());
      checks.add(model, _binding(model),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Replay zero, retained-bit and overshift boundaries, huge bus amounts,
  // all four sign states, invalid amounts and guarded power's zero/one laws.
  test('shift and power regions replay raw X/Z and modular results', () async {
    final checks = LeanChecks();
    var variableDifferences = 0;
    var constantDifferences = 0;
    for (final (w, s) in [(1, 1), (8, 3), (8, 4), (65, 130)]) {
      final dut = _ShiftPower(Logic(width: w), Logic(width: w), Logic(width: s),
          nested: true);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      final t = model.topName;
      LogicValue known(int x) => LogicValue.ofInt(x, w);
      final zero = known(0);
      final one = known(1);
      final x = LogicValue.filled(w, LogicValue.x);
      final z = LogicValue.filled(w, LogicValue.z);
      final payloads = [
        zero,
        LogicValue.filled(w, LogicValue.one),
        x,
        z,
        for (final sign in [
          LogicValue.zero,
          LogicValue.one,
          LogicValue.x,
          LogicValue.z
        ])
          LogicValue.ofIterable([
            for (var bit = 0; bit < w - 1; bit++)
              if (bit.isEven) LogicValue.z else LogicValue.one,
            sign
          ]),
        LogicValue.ofIterable(
            [LogicValue.x, for (var bit = 1; bit < w; bit++) LogicValue.zero]),
        LogicValue.ofIterable([
          for (var bit = 0; bit < w - 1; bit++) LogicValue.zero,
          LogicValue.x
        ])
      ];
      final mask = (BigInt.one << s) - BigInt.one;
      final amounts = {
        BigInt.zero,
        BigInt.one,
        BigInt.from(w - 1),
        if (BigInt.from(w) <= mask) BigInt.from(w),
        if (BigInt.from(w + 1) <= mask) BigInt.from(w + 1),
        mask
      };
      final powers = [
        (zero, zero),
        (zero, one),
        (one, zero),
        (one, known(w - 1)),
        (x, zero),
        (zero, x),
        (one, z),
        if (w > 1) ...[
          (known(2), known(w)),
          (known(3), known(6)),
        ]
      ];
      final stimulus = [
        for (final a in payloads)
          for (final amount in amounts)
            {'a': a, 'b': one, 'amount': LogicValue.ofBigInt(amount, s)},
        for (final a in payloads)
          for (final invalid in [LogicValue.x, LogicValue.z])
            {'a': a, 'b': one, 'amount': LogicValue.filled(s, invalid)},
        for (final (a, b) in powers)
          {'a': a, 'b': b, 'amount': LogicValue.ofInt(0, s)}
      ];
      final rtl = systemVerilogFourState(dut, stimulus);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      final guards = StringBuffer();
      String literal(LogicValue value) =>
          LeanSynthesizer.fourStateLiteral(value);
      for (final (j, inputs) in stimulus.indexed) {
        inputs.forEach(
            (name, value) => dut.input(name).srcConnection!.put(value));
        final a = inputs['a']!;
        final b = inputs['b']!;
        final amount = inputs['amount']!;
        final variableDiff = amount.isValid &&
            amount.toBigInt() != BigInt.zero &&
            a[w - 1] == LogicValue.z;
        final constantDiff = a[w - 1] == LogicValue.z;
        variableDifferences += variableDiff ? 1 : 0;
        constantDifferences += constantDiff ? 1 : 0;
        final app = '($t ${literal(a)} ${literal(b)} ${literal(amount)})';
        for (final port in dut.outputs.entries) {
          final differs = (port.key == 'arithmetic' && variableDiff) ||
              (port.key == 'arithmeticOne' && constantDiff);
          expect(port.value.value == rtl[j][port.key], !differs,
              reason: 'W=$w S=$s case $j ${port.key} agreement region.');
          guards.writeln(
              '#guard $app.${port.key} = ${literal(rtl[j][port.key]!)}');
        }
        guards
          ..writeln('#guard Spec.lvSarRohd ${literal(a)} ${literal(amount)} = '
              '${literal(dut.output('arithmetic').value)}')
          ..writeln('#guard Spec.lvSarRohd ${literal(a)} (LV.ofBV 1#1) = '
              '${literal(dut.output('arithmeticOne').value)}');
      }
      checks.add(model, '$guards\n${_binding(model)}',
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    expect(variableDifferences, greaterThan(0));
    expect(constantDifferences, greaterThan(0));
    await checks.run();
  });

  // Unknown data can be shifted away, but a zero exponent does not bypass
  // power's unknown-input guard.
  test('incorrect shift and power definedness claims are rejected', () async {
    final model = await leanModelOf(
        _ShiftPower(Logic(width: 8), Logic(width: 8), Logic(width: 4),
            nested: true),
        synthesizer: _synthesizer());
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_shift :
    ($t (LV.allX 8) (LV.ofBV 1#8) (LV.ofBV 8#4)).left = LV.allX 8 := by
  simp [${model.unfoldNames.join(', ')}, LV.shl, LV.allX, LV.ofBV]
theorem false_power :
    ($t (LV.allX 8) (LV.ofBV 0#8) (LV.ofBV 0#4)).power = LV.ofBV 1#8 := by
  simp [${model.unfoldNames.join(', ')}, LV.guard, LV.allX, LV.known, LV.ofBV]
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('unsolved goals'));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });
}
