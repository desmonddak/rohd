// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_four_state_control_test.dart
// Receiver-specific reached-control regions for four-state If/Else trees.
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
const _trees = {
  'primary':
      '.branch outer (.branch inner (.value a) (.value b)) (.value fallback)',
  'prioritized':
      '.branch outer (.value a) (.branch inner (.value b) (.value fallback))',
  'defaulted': '.branch outer (.value a) (.value fallback)',
  'independent': '.branch inner (.value a) (.value b)',
  'untouched': '.value fallback',
  'identical': '.branch outer (.value a) (.value a)',
};
const _controls = {
  'primary': 'outer.known && if LV.isTrue outer then inner.known else true',
  'prioritized': 'outer.known && if LV.isTrue outer then true else inner.known',
  'defaulted': 'outer.known',
  'independent': 'inner.known',
  'untouched': 'true',
  'identical': 'outer.known',
};

class _IfRegions extends Module {
  late final _IfRegions? child;

  _IfRegions(Logic outer, Logic inner, Logic a, Logic b, Logic fallback,
      {bool nested = false})
      : super(definitionName: nested ? 'IfRegionsHarness' : 'IfRegions') {
    outer = addInput('outer', outer);
    inner = addInput('inner', inner);
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    fallback = addInput('fallback', fallback, width: fallback.width);
    if (nested) {
      child = _IfRegions(outer, inner, a, b, fallback);
      for (final port in child!.outputs.entries) {
        addOutput(port.key, width: port.value.width) <= port.value;
      }
    } else {
      child = null;
      final primary = addOutput('primary', width: a.width);
      final prioritized = addOutput('prioritized', width: a.width);
      final defaulted = addOutput('defaulted', width: a.width);
      final independent = addOutput('independent', width: a.width);
      final identical = addOutput('identical', width: a.width);
      addOutput('untouched', width: a.width) <= fallback;
      Combinational([
        If(outer, then: [
          If(inner, then: [primary < a], orElse: [primary < b])
        ], orElse: [
          primary < fallback
        ]),
        If.block([
          Iff(outer, [prioritized < a]),
          ElseIf(inner, [prioritized < b]),
          Else([prioritized < fallback])
        ]),
        defaulted < fallback,
        If(outer, then: [defaulted < a]),
        If(inner, then: [independent < a], orElse: [independent < b]),
        If(outer, then: [identical < a], orElse: [identical < a]),
      ]);
    }
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('a').width
      }, widths: {
        input('a'): _w,
        input('b'): _w,
        input('fallback'): _w
      }, children: {
        if (child != null) child!: {'W': _w}
      });
}

LeanSynthesizer _synthesizer() => LeanSynthesizer(
    fourState: true,
    parameterization: (m) => m is _IfRegions ? m.parameters() : null);

String _binding(LeanModel model) {
  final t = model.topName;
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final app = '$t outer inner a b fallback';
  final buf = StringBuffer('''
theorem ${t}_region {W : Nat} : $t.Valid W ↔ 0 < W := by
  simp only [$regions] <;> omega
''');
  for (final port in _trees.keys) {
    final tree = '$t.${port}Tree outer inner a b fallback';
    buf.writeln('''
def $t.${port}Tree {W : Nat} (outer inner : LV 1) (a b fallback : LV W) :
    Spec.IfTree W := ${_trees[port]}

theorem ${t}_${port}_binding {W : Nat} (outer inner : LV 1) (a b fallback : LV W) :
    ($app).$port = ($tree).rtl := by
  by_cases ho : outer.val = 1#1 ∧ outer.inv = 0#1 <;>
    by_cases hi : inner.val = 1#1 ∧ inner.inv = 0#1 <;>
    simp [${model.unfoldNames.join(', ')}, $t.${port}Tree, Spec.IfTree.rtl, ho, hi]

theorem ${t}_${port}_controls {W : Nat} (outer inner : LV 1) (a b fallback : LV W) :
    ($tree).controlsKnown = (${_controls[port]}) := by
  simp [$t.${port}Tree, Spec.IfTree.controlsKnown]

theorem ${t}_${port}_agreement {W : Nat} (outer inner : LV 1) (a b fallback : LV W) :
    ($app).$port = ($tree).rohd ↔
      ($tree).controlsKnown = true ∨ ($app).$port = LV.allX W := by
  rw [${t}_${port}_binding]
  exact Spec.IfTree.agrees_iff _

theorem ${t}_${port}_defined {W : Nat} (h : $t.Valid W)
    (outer inner : LV 1) (a b fallback : LV W) :
    ($tree).rohd.known = true ↔
      ($tree).controlsKnown = true ∧ (($app).$port).known = true := by
  rw [${t}_${port}_binding]
  exact Spec.IfTree.defined_iff (${t}_region.mp h) _

#kernel_checked ${t}_${port}_binding
#kernel_checked ${t}_${port}_controls
#kernel_checked ${t}_${port}_agreement
#kernel_checked ${t}_${port}_defined
''');
  }
  buf.writeln('''
theorem ${t}_unreached_inner {W : Nat} (inner : LV 1) (a b fallback : LV W) :
    ($t (LV.ofBV 0#1) inner a b fallback).primary = fallback ∧
    ($t.primaryTree (LV.ofBV 0#1) inner a b fallback).controlsKnown = true ∧
    ($t (LV.ofBV 1#1) inner a b fallback).prioritized = a ∧
    ($t.prioritizedTree (LV.ofBV 1#1) inner a b fallback).controlsKnown = true := by
  simp [${t}_primary_binding, ${t}_prioritized_binding,
    $t.primaryTree, $t.prioritizedTree, Spec.IfTree.rtl,
    Spec.IfTree.controlsKnown]

#kernel_checked ${t}_region
#kernel_checked ${t}_unreached_inner
#kernel_checked Spec.IfTree.poison_refinement
#kernel_checked Spec.IfTree.unknown_branch
#kernel_checked Spec.IfTree.regions
''');
  return buf.toString();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // The arbitrary-tree theorem is independent of topology and width; each
  // concrete hardware topology is separately bound with symbolic payloads.
  test('conditional-control regions bind nested and priority If hardware',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final model = await leanModelOf(
          _IfRegions(Logic(), Logic(), Logic(width: 8), Logic(width: 8),
              Logic(width: 8),
              nested: nested),
          synthesizer: _synthesizer());
      checks.add(model, _binding(model),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Every control combination exercises reached/unreached unknowns. Raw
  // payloads distinguish all-X agreement from real X/Z/value disagreement.
  test('conditional-control replay checks exact receiver-specific regions',
      () async {
    final checks = LeanChecks();
    var knownAgreements = 0;
    var xAgreements = 0;
    var differences = 0;
    var unreachedUnknowns = 0;
    for (final w in [1, 8, 65]) {
      final dut = _IfRegions(
          Logic(), Logic(), Logic(width: w), Logic(width: w), Logic(width: w),
          nested: true);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      final t = model.topName;
      final zero = LogicValue.filled(w, LogicValue.zero);
      final one = LogicValue.filled(w, LogicValue.one);
      final x = LogicValue.filled(w, LogicValue.x);
      final z = LogicValue.filled(w, LogicValue.z);
      final partial = LogicValue.ofIterable([
        for (var bit = 0; bit < w - 1; bit++)
          if (bit.isEven) LogicValue.z else LogicValue.x,
        LogicValue.one
      ]);
      final stimulus = [
        for (final controls in fourStateAssignments({'outer': 1, 'inner': 1}))
          for (final (a, b, fallback) in [
            (zero, one, z),
            (one, zero, x),
            (x, z, zero),
            (z, x, z),
            (one, one, one),
            (partial, z, partial)
          ])
            {...controls, 'a': a, 'b': b, 'fallback': fallback}
      ];
      final rtl = systemVerilogFourState(dut, stimulus);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      String literal(LogicValue value) =>
          LeanSynthesizer.fourStateLiteral(value);
      final guards = StringBuffer();
      for (final (j, inputs) in stimulus.indexed) {
        inputs.forEach(
            (name, value) => dut.input(name).srcConnection!.put(value));
        final outer = inputs['outer']!;
        final inner = inputs['inner']!;
        final outerTrue = outer == LogicValue.one;
        final known = {
          'primary': outer.isValid && (!outerTrue || inner.isValid),
          'prioritized': outer.isValid && (outerTrue || inner.isValid),
          'defaulted': outer.isValid,
          'independent': inner.isValid,
          'untouched': true,
          'identical': outer.isValid,
        };
        final args = ['outer', 'inner', 'a', 'b', 'fallback']
            .map((name) => literal(inputs[name]!))
            .join(' ');
        for (final port in _trees.keys) {
          final knownPath = known[port]!;
          final actualRtl = rtl[j][port]!;
          final actualRohd = dut.output(port).value;
          final same = knownPath || actualRtl == x;
          expect(actualRohd == actualRtl, same,
              reason: 'W=$w case $j $port exact agreement region.');
          if (knownPath) {
            knownAgreements++;
            if (!outer.isValid || !inner.isValid) {
              unreachedUnknowns++;
            }
          } else if (same) {
            xAgreements++;
          } else {
            differences++;
          }
          guards
            ..writeln('#guard ($t $args).$port = ${literal(actualRtl)}')
            ..writeln(
                '#guard ($t.${port}Tree $args).rohd = ${literal(actualRohd)}')
            ..writeln(
                '#guard ($t.${port}Tree $args).controlsKnown = $knownPath');
        }
      }
      checks.add(model, '${_binding(model)}\n$guards',
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    expect(knownAgreements, greaterThan(0));
    expect(xAgreements, greaterThan(0));
    expect(differences, greaterThan(0));
    expect(unreachedUnknowns, greaterThan(0));
    await checks.run();
  });

  // An unknown If condition is not a mux merge, and ROHD does not recover
  // a known value merely because the unknown condition's branches agree.
  test('false conditional equivalence and poison-cancellation claims fail',
      () async {
    final model = await leanModelOf(
        _IfRegions(
            Logic(), Logic(), Logic(width: 8), Logic(width: 8), Logic(width: 8),
            nested: true),
        synthesizer: _synthesizer());
    final t = model.topName;
    final claims = [
      '''
theorem false_if_mux :
    ($t (LV.allX 1) (LV.ofBV 0#1) (LV.ofBV 255#8) (LV.ofBV 0#8)
      (LV.ofBV 0#8)).defaulted =
      LV.mux (LV.allX 1) (LV.ofBV 255#8) (LV.ofBV 0#8) := by
  simp [${model.unfoldNames.join(', ')}, LV.isTrue, LV.mux, LV.allX, LV.ofBV, LV.known]
''',
      '''
theorem false_poison_cancel :
    (Spec.IfTree.branch (LV.allX 1) (.value (LV.ofBV 1#8))
      (.value (LV.ofBV 1#8))).rohd = LV.ofBV 1#8 := by
  simp [Spec.IfTree.rohd, LV.allX, LV.ofBV, LV.known]
'''
    ];
    for (final claim in claims) {
      final result = await (LeanChecks()
            ..add(model, claim, imports: const ['Rohd.Spec.FourStateRegions']))
          .build();
      expect(result, isNotNull);
      expect(result!.exitCode, isNot(0));
      expect(result.output, contains('unsolved goals'));
      expect(result.output, isNot(contains('Unknown identifier')));
      expect(result.output, isNot(contains('type mismatch')));
    }
  });
}
