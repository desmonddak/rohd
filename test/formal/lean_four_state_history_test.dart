// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_four_state_history_test.dart
// Symbolic-width synchronous four-state register histories and recovery.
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

class _RegisterHistory extends Module {
  late final _RegisterHistory? _child;

  Logic get q => output('q');

  _RegisterHistory(
      Logic clk, Logic reset, Logic enable, Logic data, Logic resetValue,
      {bool nested = false})
      : super(
            definitionName: 'FourRegisterHistory_W${data.width}'
                '${nested ? 'Harness' : ''}') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    enable = addInput('enable', enable);
    data = addInput('data', data, width: data.width);
    resetValue = addInput('resetValue', resetValue, width: resetValue.width);
    addOutput('q', width: data.width);
    if (nested) {
      _child = _RegisterHistory(clk, reset, enable, data, resetValue);
      q <= _child!.q;
    } else {
      _child = null;
      q <= flop(clk, data, en: enable, reset: reset, resetValue: resetValue);
    }
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('data').width
      }, widths: {
        input('data'): _w,
        input('resetValue'): _w,
      }, children: {
        if (_child != null) _child: {'W': _w}
      });
}

LeanSynthesizer _synthesizer() => LeanSynthesizer(
    fourState: true,
    parameterization: (m) => m is _RegisterHistory ? m.parameters() : null);

String _binding(LeanModel model) {
  final t = model.topName;
  final state = model.topDefinition.result.modelStateElements.entries.single;
  var field = state.key;
  if (state.value is Module) {
    final child = model.definitions
        .singleWhere((d) => identical(d.result.module, state.value));
    field += '.${child.result.modelStateElements.keys.single}';
  }
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final unfold = model.unfoldNames
      .where((name) => !name.startsWith('Rohd.LV.'))
      .join(', ');
  return '''
def $t.sample {W : Nat} (i : $t.In W) : Spec.FourRegister.Input W :=
  ⟨i.data, i.enable, i.reset, i.resetValue⟩

theorem ${t}_region {W : Nat} : $t.Valid W ↔ 0 < W := by
  simp only [$regions] <;> omega

theorem ${t}_next {W : Nat} (s : $t.State W) (i : $t.In W) :
    ($t.stepIn s i).$field = Spec.FourRegister.rtlNext s.$field ($t.sample i) := by
  simp [$t.stepIn, $t.cycleIn, $unfold, $t.sample,
    Spec.FourRegister.rtlNext, Spec.FourRegister.tree, Spec.IfTree.rtl]

theorem ${t}_run {W : Nat} (s : $t.State W) (inputs : List ($t.In W)) :
    ($t.runState s inputs).$field =
      inputs.foldl (fun q i => Spec.FourRegister.rtlNext q ($t.sample i)) s.$field := by
  exact Spec.runState_refines $t.stepIn
    (fun q i => Spec.FourRegister.rtlNext q ($t.sample i))
    (fun state => state.$field) ${t}_next s inputs

theorem ${t}_rohd_history_known {W : Nat} (h : $t.Valid W)
    (initial : LV W) (inputs : List ($t.In W)) :
    (Spec.FourRegister.rohdRun initial (inputs.map $t.sample)).known =
      (inputs.map $t.sample).foldl Spec.FourRegister.nextKnown initial.known := by
  exact Spec.FourRegister.run_known (${t}_region.mp h) initial _

#kernel_checked ${t}_region
#kernel_checked ${t}_next
#kernel_checked ${t}_run
#kernel_checked ${t}_rohd_history_known
#kernel_checked Spec.FourRegister.step_agrees
#kernel_checked Spec.FourRegister.runs_agree
#kernel_checked Spec.FourRegister.run_known
#kernel_checked Spec.FourRegister.capture
#kernel_checked Spec.FourRegister.stalled
#kernel_checked Spec.FourRegister.reset_recovery
#kernel_checked Spec.FourRegister.capture_recovery
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Both topologies bind their next-state projection and arbitrary-length
  // runs with fully symbolic data and reset-value rails.
  test('four-state synchronous registers have symbolic arbitrary-run bindings',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final model = await leanModelOf(
          _RegisterHistory(
              Logic(), Logic(), Logic(), Logic(width: 8), Logic(width: 8),
              nested: nested),
          synthesizer: _synthesizer());
      checks.add(model, _binding(model),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Keep the real startup states distinct, then poison, stall and recover.
  // Each observation precedes its edge; a terminal sample observes the last
  // tested transition. No X/Z clock or asynchronous-reset claim is made.
  test('raw register histories preserve poison and recover on overwrites',
      () async {
    final checks = LeanChecks();
    var heldDivergences = 0;
    var recoveries = 0;
    for (final w in [1, 8, 65]) {
      final clk = SimpleClockGenerator(10).clk;
      final dut = _RegisterHistory(clk, Logic()..put(0), Logic()..put(0),
          Logic(width: w)..put(0), Logic(width: w)..put(0),
          nested: true);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      final zero = LogicValue.filled(w, LogicValue.zero);
      final one = LogicValue.filled(w, LogicValue.one);
      final x = LogicValue.filled(w, LogicValue.x);
      final z = LogicValue.filled(w, LogicValue.z);
      final partial = LogicValue.ofIterable([
        for (var bit = 0; bit < w - 1; bit++) LogicValue.zero,
        LogicValue.z
      ]);
      final actions = [
        (LogicValue.one, LogicValue.x, z, zero),
        (LogicValue.zero, LogicValue.zero, x, z),
        (LogicValue.x, LogicValue.zero, one, zero),
        for (var n = 0; n < 4; n++)
          (LogicValue.zero, LogicValue.zero, one, one),
        (LogicValue.zero, LogicValue.one, z, zero),
        (LogicValue.zero, LogicValue.one, one, zero),
        (LogicValue.zero, LogicValue.x, zero, zero),
        (LogicValue.zero, LogicValue.zero, zero, zero),
        (LogicValue.one, LogicValue.z, x, one),
        (LogicValue.one, LogicValue.zero, zero, z),
        (LogicValue.one, LogicValue.x, one, x),
        for (final (j, c)
            in fourStateAssignments({'reset': 1, 'enable': 1}).indexed)
          (
            c['reset']!,
            c['enable']!,
            [zero, one, x, z, partial][j % 5],
            [z, x, one, partial, zero][j % 5]
          ),
        (LogicValue.one, LogicValue.x, x, one),
        (LogicValue.zero, LogicValue.zero, zero, zero),
      ];
      final stimulus = [
        for (final (reset, enable, data, resetValue) in actions)
          {
            'reset': reset,
            'enable': enable,
            'data': data,
            'resetValue': resetValue
          }
      ];
      final rtl = systemVerilogFourState(dut, stimulus, clock: 'clk');
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      final rohd = await rohdFourStateTrace(dut, clk, stimulus);
      expect(rtl.first['q'], x);
      expect(rohd.first['q'], z);
      final guards = StringBuffer();
      String literal(LogicValue value) =>
          LeanSynthesizer.fourStateLiteral(value);
      for (final (j, input) in stimulus.indexed) {
        model.addVector({'clk': LogicValue.zero, ...input}, rtl[j]);
        if (j + 1 == stimulus.length) {
          continue;
        }
        final before = rohd[j]['q']!;
        final after = rohd[j + 1]['q']!;
        final sample = '⟨${literal(input['data']!)},'
            ' ${literal(input['enable']!)}, ${literal(input['reset']!)},'
            ' ${literal(input['resetValue']!)}⟩';
        guards
          ..writeln('#guard Spec.FourRegister.rohdNext ${literal(before)}'
              ' $sample = ${literal(after)}')
          ..writeln('#guard Spec.FourRegister.nextKnown ${before.isValid}'
              ' $sample = ${after.isValid}');
        if (rohd[j]['q'] != rtl[j]['q']) {
          if (input['reset'] == LogicValue.zero &&
              input['enable'] == LogicValue.zero) {
            expect(rohd[j + 1]['q'], rohd[j]['q']);
            expect(rtl[j + 1]['q'], rtl[j]['q']);
            heldDivergences++;
          }
          if (rohd[j + 1]['q'] == rtl[j + 1]['q']) {
            recoveries++;
          }
        }
      }
      checks.add(model, '${_binding(model)}\n${model.vectorGuards()}\n$guards',
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    expect(heldDivergences, greaterThan(0));
    expect(recoveries, greaterThan(0));
    await checks.run();
  });

  // Controls and history matter independently of whether payloads are known.
  test('false four-state register repair and defined-reset claims fail',
      () async {
    final model = await leanModelOf(
        _RegisterHistory(Logic(), Logic(), Logic(), Logic(), Logic()),
        synthesizer: _synthesizer());
    final claims = [
      '''
theorem false_stall_repairs :
    Spec.FourRegister.rohdNext (LV.allX 1)
      ⟨LV.ofBV 1#1, LV.ofBV 0#1, LV.ofBV 0#1, LV.ofBV 0#1⟩ = LV.ofBV 0#1 := by
  simp [Spec.FourRegister.rohdNext, Spec.FourRegister.tree,
    Spec.IfTree.rohd, LV.isTrue, LV.allX, LV.ofBV, LV.ext_iff]
''',
      '''
theorem false_unknown_reset_loads :
    Spec.FourRegister.rohdNext (LV.ofBV 0#1)
      ⟨LV.ofBV 1#1, LV.ofBV 1#1, LV.allX 1, LV.ofBV 0#1⟩ = LV.ofBV 1#1 := by
  simp [Spec.FourRegister.rohdNext, Spec.FourRegister.tree,
    Spec.IfTree.rohd, LV.isTrue, LV.allX, LV.ofBV, LV.known, LV.ext_iff]
''',
      '''
theorem false_reset_always_defined :
    (Spec.FourRegister.rohdNext (LV.ofBV 0#1)
      ⟨LV.ofBV 1#1, LV.ofBV 0#1, LV.ofBV 1#1, LV.allX 1⟩).known = true := by
  simp [Spec.FourRegister.rohdNext, Spec.FourRegister.tree,
    Spec.IfTree.rohd, LV.isTrue, LV.allX, LV.ofBV, LV.known]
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
