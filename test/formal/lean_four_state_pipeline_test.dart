// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_four_state_pipeline_test.dart
// Composed four-state histories across independently clocked typed stages.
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
const _v = LeanWidthExpr.parameter('V');

class _Payload extends LogicStructure {
  final int dataWidth;
  final int tagWidth;
  Logic get data => elements[0];
  Logic get tag => elements[1];

  _Payload(this.dataWidth, this.tagWidth, {String? name})
      : super([
          Logic(name: 'data', width: dataWidth),
          Logic(name: 'tag', width: tagWidth)
        ], name: name ?? 'payload');

  @override
  _Payload clone({String? name}) => _Payload(dataWidth, tagWidth, name: name);
}

Map<Logic, LeanWidthExpr> _widths(_Payload payload) =>
    {payload.data: _w, payload.tag: _v};

LeanParameterization _layout(_Payload data, _Payload q, Logic? resetValue,
        Map<Module, Map<String, LeanWidthExpr>> children) =>
    LeanParameterization(values: {
      'W': data.dataWidth,
      'V': data.tagWidth
    }, widths: {
      ..._widths(data),
      ..._widths(q),
      if (resetValue is _Payload) ..._widths(resetValue)
    }, children: children);

class _Stage extends Module {
  final int index;
  late final FlipFlop<_Payload>? _register;
  _Payload get q => output('q') as _Payload;

  _Stage(this.index, Logic clk, Logic reset, Logic enable, _Payload data,
      _Payload resetValue)
      : super(
            definitionName:
                'FourStage_S${index}_W${data.dataWidth}_V${data.tagWidth}') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    enable = addInput('enable', enable);
    data = addTypedInput('data', data);
    resetValue = addTypedInput('resetValue', resetValue);
    final q = addTypedOutput('q', data.clone);
    final transformed = data.clone(name: 'transformed');
    transformed.data <= (index == 1 ? ~data.data : data.data);
    transformed.tag <= (index == 2 ? ~data.tag : data.tag);
    if (index == 1) {
      _register = null;
      Sequential.multi(
          [],
          [
            If(enable, then: [q < transformed])
          ],
          negedgeTriggers: [clk],
          reset: ~reset,
          asyncReset: true,
          resetValues: {q: resetValue});
    } else {
      _register = FlipFlop<_Payload>(clk, transformed,
          en: enable,
          reset: reset,
          asyncReset: index == 2,
          resetValue: index == 2 ? 0 : resetValue);
      q <= _register!.q;
    }
  }
}

class _FourPipeline extends Module {
  late final _FourPipeline? _child;
  final _stages = <_Stage>[];
  _Payload q(int k) => output('q$k') as _Payload;

  _FourPipeline(Map<String, Logic> signals, {bool nested = false})
      : super(definitionName: 'FourPipeline${nested ? 'Harness' : ''}') {
    final ports = <String, Logic>{};
    for (final (name, signal) in signals.entries.map((e) => (e.key, e.value))) {
      ports[name] = signal is _Payload
          ? addTypedInput(name, signal)
          : addInput(name, signal);
    }
    final data = ports['data']! as _Payload;
    for (var k = 0; k < 3; k++) {
      addTypedOutput('q$k', data.clone);
    }
    if (nested) {
      _child = _FourPipeline(ports);
      for (var k = 0; k < 3; k++) {
        q(k) <= _child!.q(k);
      }
    } else {
      _child = null;
      for (var k = 0; k < 3; k++) {
        final stage = _Stage(
            k,
            ports['clk$k']!,
            ports['reset$k']!,
            ports['enable$k']!,
            k == 0 ? data : _stages.last.q,
            ports['rv$k']! as _Payload);
        _stages.add(stage);
        q(k) <= stage.q;
      }
    }
  }

  _FourPipeline.atWidths(int w, int v, {bool nested = false})
      : this({
          'data': _Payload(w, v)..put(0),
          for (var k = 0; k < 3; k++) ...{
            'clk$k': Logic()..put(k == 1 ? 1 : 0),
            'reset$k': Logic()..put(k == 1 ? 1 : 0),
            'enable$k': Logic()..put(0),
            'rv$k': _Payload(w, v)..put(0)
          }
        }, nested: nested);
}

LeanParameterization? _parameters(Module module) {
  if (module is _FourPipeline) {
    final children = <Module>[
      if (module._child != null) module._child,
      ...module._stages
    ];
    final base = _layout(module.input('data') as _Payload, module.q(0), null, {
      for (final child in children) child: {'W': _w, 'V': _v}
    });
    return LeanParameterization(
        values: base.values,
        widths: {
          ...base.widths,
          for (var k = 0; k < 3; k++) ...{
            ..._widths(module.q(k)),
            ..._widths(module.input('rv$k') as _Payload)
          }
        },
        children: base.children);
  }
  if (module is _Stage) {
    return _layout(module.input('data') as _Payload, module.q,
        module.input('resetValue'), {
      if (module._register != null) module._register: {'W': _w, 'V': _v}
    });
  }
  if (module is FlipFlop<_Payload>) {
    return _layout(module.input('d') as _Payload, module.q,
        module.tryInput('resetValue'), {});
  }
  return null;
}

String _binding(LeanModel model) {
  final t = model.topName;
  final top = model.top as _FourPipeline;
  final dut = top._child ?? top;
  String childField(Module parent, Module child) => model.definitions
      .singleWhere((d) => identical(d.result.module, parent))
      .result
      .modelStateElements
      .entries
      .singleWhere((e) => identical(e.value, child))
      .key;
  final parentPath = top._child == null ? '' : '${childField(top, dut)}.';
  final paths = <String>[];
  for (final stage in dut._stages) {
    final register = stage._register;
    final suffix = register == null ? '' : '${childField(stage, register)}.';
    paths.add('$parentPath${childField(dut, stage)}.$suffix');
  }
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final unfold = model.unfoldNames
      .where((name) => !name.startsWith('Rohd.LV.'))
      .join(', ');
  final buf = StringBuffer('''
theorem ${t}_region {W V : Nat} : $t.Valid W V ↔ 0 < W ∧ 0 < V := by
  simp only [$regions] <;> omega
#kernel_checked ${t}_region
def $t.rising (k : Fin 3) : Bool := k.val != 1
def $t.asynchronous (k : Fin 3) : Bool := k.val != 0
''');
  for (final (label, width, offset, invertAt) in [
    ('data', 'W', '0', 1),
    ('tag', 'V', 'W', 2)
  ]) {
    final states = <String>[];
    for (final (k, stage) in dut._stages.indexed) {
      final register = stage._register;
      final owner = register ?? stage;
      final payload = register?.q ?? stage.q;
      final leaf = label == 'data' ? payload.data : payload.tag;
      final key = model.definitions
          .singleWhere((d) => identical(d.result.module, owner))
          .result
          .modelStateElements
          .entries
          .singleWhere((e) =>
              identical(e.value, leaf) ||
              identical(e.value, leaf.srcConnection))
          .key;
      final resetHistory = k == 0
          ? '(LV.ofBV 0#1)'
          : 's.${paths[k]}previous_reset${k == 1 ? '_inverted' : ''}';
      states.add('⟨s.${paths[k]}previous_clk, $resetHistory,'
          ' s.${paths[k]}$key⟩');
    }
    buf.writeln('''
def $t.${label}Functions (W V : Nat) (k : Fin 3) (x : LV $width) : LV $width :=
  if k.val = $invertAt then LV.not x else x
def $t.${label}State {W V : Nat} (s : $t.State W V) : Spec.FourPipeline.State 3 $width :=
  fun k => if k.val = 0 then ${states[0]} else if k.val = 1 then ${states[1]} else ${states[2]}
def $t.${label}Input {W V : Nat} (i : $t.In W V) : Spec.FourPipeline.Input 3 $width :=
  ⟨LV.extract ($offset) $width i.data, fun k =>
    if k.val = 0 then ⟨i.clk0, i.reset0, i.enable0, LV.extract ($offset) $width i.rv0⟩
    else if k.val = 1 then ⟨i.clk1, LV.not i.reset1, i.enable1, LV.extract ($offset) $width i.rv1⟩
    else ⟨i.clk2, i.reset2, i.enable2, LV.ofBV 0#$width⟩⟩

theorem ${t}_${label}_event {W V : Nat} (s : $t.State W V) (i : $t.In W V) :
    $t.${label}State ($t.stepIn s i) =
      Spec.FourPipeline.next true ($t.${label}Functions W V) $t.rising $t.asynchronous
        ($t.${label}State s) ($t.${label}Input i) := by
  funext k
  rcases k with ⟨k, hk⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  all_goals
    simp (disch := omega) [$t.${label}State, $t.${label}Input, $t.${label}Functions,
      $t.rising, $t.asynchronous, $t.stepIn, $t.cycleIn, $unfold,
      Spec.FourPipeline.next, Spec.FourPipeline.predecessor, Spec.FourPipeline.stageNext,
      Spec.FourPipeline.Control.sample, Spec.FourAsync.rtlNext, Spec.FourAsync.triggered,
      Spec.FourEvent.rtlNext, Spec.FourRegister.rtlNext, Spec.FourRegister.tree, Spec.IfTree.rtl,
      LV.cast, LV.extract, LV.append, LV.not,
      BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb',
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, or_comm]

theorem ${t}_${label}_run {W V : Nat} (s : $t.State W V) (events : List ($t.In W V)) :
    $t.${label}State ($t.runState s events) =
      events.foldl (fun state i => Spec.FourPipeline.next true ($t.${label}Functions W V)
        $t.rising $t.asynchronous state ($t.${label}Input i)) ($t.${label}State s) := by
  exact Spec.runState_refines $t.stepIn
    (fun state i => Spec.FourPipeline.next true ($t.${label}Functions W V)
      $t.rising $t.asynchronous state ($t.${label}Input i))
    $t.${label}State ${t}_${label}_event s events
#kernel_checked ${t}_${label}_event
#kernel_checked ${t}_${label}_run

theorem ${t}_${label}_backends {W V : Nat}
    (s : $t.State W V) (events : List ($t.In W V))
    (hh : Spec.FourPipeline.historiesKnown ($t.${label}State s))
    (hs : ∀ i ∈ events, Spec.FourPipeline.safe ($t.${label}Input i)) :
    $t.${label}State ($t.runState s events) =
      events.foldl (fun state i => Spec.FourPipeline.next false ($t.${label}Functions W V)
        $t.rising $t.asynchronous state ($t.${label}Input i)) ($t.${label}State s) := by
  rw [${t}_${label}_run]
  have h := Spec.FourPipeline.runs_agree ($t.${label}Functions W V)
    $t.rising $t.asynchronous ($t.${label}State s) (events.map $t.${label}Input) hh
    (by intro i hi; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; exact hs j hj)
  simpa only [List.foldl_map] using h

theorem ${t}_${label}_recovery {W V : Nat}
    (a : $t.State W V) (b : Spec.FourPipeline.State 3 $width)
    (before suffix : List ($t.In W V)) (normal armed fire : $t.In W V)
    (values : Fin 3 → LV $width) (data : LV $width)
    (hn : $t.${label}Input normal = Spec.FourPipeline.resetInput $t.rising values false false data)
    (ha : $t.${label}Input armed = Spec.FourPipeline.resetInput $t.rising values true false data)
    (hf : $t.${label}Input fire = Spec.FourPipeline.resetInput $t.rising values true true data)
    (hs : ∀ i ∈ suffix, Spec.FourPipeline.safe ($t.${label}Input i)) :
    $t.${label}State ($t.runState a (before ++ normal :: armed :: fire :: suffix)) =
      (before ++ normal :: armed :: fire :: suffix).foldl
        (fun state i => Spec.FourPipeline.next false ($t.${label}Functions W V)
          $t.rising $t.asynchronous state ($t.${label}Input i)) b := by
  rw [${t}_${label}_run]
  have h := Spec.FourPipeline.recovery_after_prefix ($t.${label}Functions W V)
    $t.rising $t.asynchronous ($t.${label}State a) b
    (before.map $t.${label}Input) (suffix.map $t.${label}Input) values data
    (by intro i hi; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi; exact hs j hj)
  simpa only [List.foldl_map, List.foldl_append, List.foldl_cons, hn, ha, hf] using h

theorem ${t}_${label}_settles {W V : Nat}
    (states : Nat → $t.State W V) (inputs : Nat → $t.In W V)
    (bounds : Nat → Nat) (start : Nat) (x : LV $width)
    (steps : ∀ time, states (time + 1) = $t.stepIn (states time) (inputs time))
    (hh : ∀ time, Spec.FourPipeline.historiesKnown ($t.${label}State (states time)))
    (hs : ∀ time, Spec.FourPipeline.safe ($t.${label}Input (inputs time)))
    (hr : ∀ time k, (($t.${label}Input (inputs time)).controls k).reset = LV.ofBV 0#1)
    (stable : ∀ time, start ≤ time → ($t.${label}Input (inputs time)).data = x)
    (response : ∀ k : Fin 3, ∀ time, start ≤ time →
      ∃ edge, time ≤ edge ∧ edge ≤ time + bounds k.val ∧
        Spec.FourPipeline.capture ($t.rising k) ($t.${label}State (states edge) k)
          (($t.${label}Input (inputs edge)).controls k) = true) :
    ∃ time, start ≤ time ∧ time ≤ start + Spec.pipelineEventDelay bounds 3 ∧
      ∀ u, time ≤ u →
        ($t.${label}State (states u) ⟨2, by omega⟩).value =
          Spec.pipelineCompose
            (fun j => if h : j < 3 then $t.${label}Functions W V ⟨j, h⟩ else id) 3 x := by
  simpa only [Spec.FourPipeline.signal, dite_eq_left (by omega : 2 < 3)] using
    Spec.FourPipeline.independent_settles true ($t.${label}Functions W V)
      $t.rising $t.asynchronous (fun time => $t.${label}State (states time))
      (fun time => $t.${label}Input (inputs time)) bounds start x
      (fun time => by rw [steps time]; exact ${t}_${label}_event _ _)
      hh hs hr stable response
#kernel_checked ${t}_${label}_backends
#kernel_checked ${t}_${label}_recovery
#kernel_checked ${t}_${label}_settles
''');
  }
  buf.writeln('''
#kernel_checked Spec.FourPipeline.held
#kernel_checked Spec.FourPipeline.rohd_invalid
#kernel_checked Spec.FourPipeline.next_agrees
#kernel_checked Spec.FourPipeline.runs_agree
#kernel_checked Spec.FourPipeline.reset_recovery
#kernel_checked Spec.FourPipeline.recovery_after_prefix
#kernel_checked Spec.FourPipeline.capture_or_hold
#kernel_checked Spec.FourPipeline.poison_capture
#kernel_checked Spec.FourPipeline.independent_settles
''');
  return buf.toString();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Both projections retain every stage and trigger history; W and V remain
  // independent Lean variables rather than concrete width sweeps.
  test('four-state typed pipelines bind complete composed event histories',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final model = await leanModelOf(
          _FourPipeline.atWidths(3, 2, nested: nested),
          synthesizer: LeanSynthesizer(
              eventDriven: true,
              fourState: true,
              parameterization: _parameters));
      checks.add(model, _binding(model),
          imports: const ['Rohd.Spec.FourPipeline']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Controls settle before edges. Coincident edges sample old stage values;
  // invalid triggers then expose backend divergence and downstream poisoning.
  test('four-state typed pipelines replay poison stalls and reset recovery',
      () async {
    final checks = LeanChecks();
    for (final (w, v) in [(1, 2), (8, 3), (65, 2)]) {
      final dut = _FourPipeline.atWidths(w, v, nested: true);
      final model = await leanModelOf(dut,
          synthesizer: LeanSynthesizer(
              eventDriven: true,
              fourState: true,
              parameterization: _parameters));
      final width = w + v;
      final zero = LogicValue.filled(width, LogicValue.zero);
      final one = LogicValue.filled(width, LogicValue.one);
      final x = LogicValue.filled(width, LogicValue.x);
      final z = LogicValue.filled(width, LogicValue.z);
      final mixed = [
        LogicValue.filled(w, LogicValue.z),
        LogicValue.filled(v, LogicValue.x)
      ].rconcat();
      final events = <Map<String, LogicValue>>[];
      var current = {
        'data': zero,
        for (var k = 0; k < 3; k++) ...{
          'clk$k': k == 1 ? LogicValue.one : LogicValue.zero,
          'reset$k': k == 1 ? LogicValue.one : LogicValue.zero,
          'enable$k': LogicValue.zero,
          'rv$k': k == 1 ? one : zero
        }
      };
      int event(Map<String, LogicValue> change) {
        current = {...current, ...change};
        events.add(current);
        return events.length - 1;
      }

      event({});
      final normal =
          event({for (var k = 0; k < 3; k++) 'enable$k': LogicValue.x});
      final armed = event({
        'reset0': LogicValue.one,
        'reset1': LogicValue.zero,
        'reset2': LogicValue.one
      });
      final fire = event({
        'clk0': LogicValue.one,
        'clk1': LogicValue.zero,
        'clk2': LogicValue.one
      });
      event({for (var k = 0; k < 3; k++) 'enable$k': LogicValue.zero});
      event({
        'reset0': LogicValue.zero,
        'reset1': LogicValue.one,
        'reset2': LogicValue.zero
      });
      event({
        'clk0': LogicValue.zero,
        'clk1': LogicValue.one,
        'clk2': LogicValue.zero
      });
      event({
        'data': mixed,
        for (var k = 0; k < 3; k++) 'enable$k': LogicValue.one
      });
      final coincident = event({
        'clk0': LogicValue.one,
        'clk1': LogicValue.zero,
        'clk2': LogicValue.one
      });
      final heldData = event({'data': one});
      final invalid = event({'clk1': LogicValue.x});
      final heldInvalid = event({'data': zero});
      event({'clk2': LogicValue.zero});
      final propagated = event({'clk2': LogicValue.one});
      event({'enable2': LogicValue.zero});
      final invalidReset = event({'reset1': LogicValue.zero});
      final normalizeClock = event({'clk1': LogicValue.one});
      event({'reset1': LogicValue.one});
      final localRecovery = event({'reset1': LogicValue.zero});
      final downstreamRecovery = event({'reset2': LogicValue.one});
      event({'reset1': LogicValue.one, 'reset2': LogicValue.zero});
      event({
        'clk0': LogicValue.zero,
        'clk1': LogicValue.one,
        'clk2': LogicValue.zero
      });
      event({'enable2': LogicValue.one});
      event({'clk0': LogicValue.one});
      event({});
      event({'clk1': LogicValue.zero});
      event({});
      event({'clk2': LogicValue.one});

      final rtl = systemVerilogFourState(dut, events);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      final rohd = await rohdEventTrace(dut, events);
      expect(rtl.first, {'q0': x, 'q1': x, 'q2': x});
      expect(rohd.first, {'q0': z, 'q1': z, 'q2': z});
      expect(rohd[armed]['q0'], z);
      expect(rtl[armed]['q0'], x);
      final oldValue = [
        LogicValue.filled(w, LogicValue.one),
        LogicValue.filled(v, LogicValue.zero)
      ].rconcat();
      for (final trace in [rtl, rohd]) {
        expect(trace[fire], {'q0': zero, 'q1': one, 'q2': zero});
        expect(
            trace[coincident], {'q0': mixed, 'q1': oldValue, 'q2': oldValue});
        expect(trace[heldData], trace[coincident]);
        expect(trace.last, {'q0': zero, 'q1': oldValue, 'q2': one});
        expect(trace[downstreamRecovery]['q2'], zero);
      }
      expect(rtl[invalid]['q1'], oldValue);
      expect(rohd[invalid]['q1'], x);
      expect(rohd[heldInvalid]['q1'], x);
      expect(rohd[propagated]['q2'], x);
      expect(rtl[propagated]['q2'], one);
      expect(rohd[invalidReset]['q1'], x);
      expect(rohd[normalizeClock]['q1'], x);
      expect(rohd[localRecovery]['q1'], one);
      expect(rohd[localRecovery]['q2'], x,
          reason: 'A local reset does not flush a stalled downstream stage.');

      final t = model.topName;
      final guards = StringBuffer();
      String literal(LogicValue value) =>
          LeanSynthesizer.fourStateLiteral(value);
      var prior = {'q0': z, 'q1': z, 'q2': z};
      var clocks = List.filled(3, LogicValue.zero);
      var resets = List.filled(3, LogicValue.zero);
      String inputLiteral(Map<String, LogicValue> input) {
        final fields = input.entries
            .map((e) => '${e.key} := ${literal(e.value)}')
            .join(', ');
        return '({$fields} : $t.In $w $v)';
      }

      for (final (j, input) in events.indexed) {
        model.addVector(input, rtl[j]);
        for (final (label, offset, leafWidth) in [
          ('data', 0, w),
          ('tag', w, v)
        ]) {
          final states = <String>[];
          for (var k = 0; k < 3; k++) {
            final value = prior['q$k']!.getRange(offset, offset + leafWidth);
            states.add('⟨${literal(clocks[k])}, ${literal(resets[k])},'
                ' ${literal(value)}⟩');
          }
          for (var k = 0; k < 3; k++) {
            final value = rohd[j]['q$k']!.getRange(offset, offset + leafWidth);
            guards.writeln('#guard (Spec.FourPipeline.next false'
                ' ($t.${label}Functions $w $v) $t.rising $t.asynchronous'
                ' (fun k => if k.val = 0 then ${states[0]}'
                ' else if k.val = 1 then ${states[1]} else ${states[2]})'
                ' ($t.${label}Input ${inputLiteral(input)})'
                ' ⟨$k, by omega⟩).value = ${literal(value)}');
          }
        }
        prior = rohd[j];
        clocks = [for (var k = 0; k < 3; k++) input['clk$k']!];
        resets = [LogicValue.zero, ~input['reset1']!, input['reset2']!];
      }
      for (final (label, leafWidth, offset) in [
        ('data', w, 0),
        ('tag', v, w)
      ]) {
        final values = '(fun k : Fin 3 => if k.val = 1 then'
            ' ${literal(one.getRange(offset, offset + leafWidth))}'
            ' else ${literal(zero.getRange(offset, offset + leafWidth))})';
        for (final (index, asserted, clocked) in [
          (normal, false, false),
          (armed, true, false),
          (fire, true, true)
        ]) {
          guards.writeln('example : $t.${label}Input'
              ' ${inputLiteral(events[index])} ='
              ' Spec.FourPipeline.resetInput $t.rising $values'
              ' $asserted $clocked (LV.ofBV 0#$leafWidth) := by'
              ' unfold $t.${label}Input Spec.FourPipeline.resetInput;'
              ' congr 1; funext k; rcases k with ⟨k, hk⟩;'
              ' rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega)'
              ' with rfl | rfl | rfl'
              ' <;> rfl');
        }
      }
      checks.add(model, '${_binding(model)}\n${model.vectorGuards()}\n$guards',
          imports: const ['Rohd.Spec.FourPipeline']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Each closed counterexample is rejected separately, not masked by the
  // first failure or by an unrelated syntax/type error.
  test('false four-state pipeline composition claims are rejected', () async {
    final model = await leanModelOf(_FourPipeline.atWidths(1, 1),
        synthesizer: LeanSynthesizer(eventDriven: true, fourState: true));
    const prelude = '''
def rising (k : Fin 3) : Bool := k.val != 1
def asynchronous (k : Fin 3) : Bool := k.val != 0
def fs (k : Fin 3) (x : LV 1) := if k.val = 1 then LV.not x else x
def initial (k : Fin 3) : Spec.FourAsync.State 1 :=
  ⟨LV.ofBV (if rising k then 0#1 else 1#1), LV.ofBV 0#1, LV.ofBV 0#1⟩
def sampling : Spec.FourPipeline.Input 3 1 :=
  ⟨LV.ofBV 0#1, fun k => ⟨LV.ofBV (if rising k then 1#1 else 0#1),
    LV.ofBV 0#1, LV.ofBV 1#1, LV.ofBV 0#1⟩⟩
''';
    const claims = [
      '''
theorem false_same_event_propagation :
    (Spec.FourPipeline.next true fs rising asynchronous initial sampling ⟨2, by omega⟩).value =
      LV.ofBV 1#1 := by decide
''',
      '''
def invalid : Spec.FourPipeline.Input 3 1 :=
  {sampling with controls := fun k =>
    {sampling.controls k with clock := if k.val = 1 then LV.allX 1 else (initial k).clock}}
theorem false_unrestricted_agreement :
    (Spec.FourPipeline.next true fs rising asynchronous initial invalid ⟨1, by omega⟩).value =
      (Spec.FourPipeline.next false fs rising asynchronous initial invalid ⟨1, by omega⟩).value := by decide
''',
      '''
def stale (k : Fin 3) : Spec.FourAsync.State 1 := {initial k with value := LV.ofBV 1#1}
def localReset : Spec.FourPipeline.Input 3 1 :=
  {sampling with controls := fun k =>
    {sampling.controls k with clock := (initial k).clock,
      reset := LV.ofBV (if k.val = 1 then 1#1 else 0#1)}}
theorem false_local_reset_flush :
    (Spec.FourPipeline.next false fs rising asynchronous stale localReset ⟨2, by omega⟩).value =
      LV.ofBV 0#1 := by decide
'''
    ];
    for (final claim in claims) {
      final result = await (LeanChecks()
            ..add(model, '$prelude\n$claim',
                imports: const ['Rohd.Spec.FourPipeline']))
          .build();
      expect(result, isNotNull);
      expect(result!.exitCode, isNot(0));
      expect(result.output, contains('decide'));
      expect(result.output, isNot(contains('Unknown identifier')));
      expect(result.output, isNot(contains('type mismatch')));
    }
  });
}
