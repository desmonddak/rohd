// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_clock_events_test.dart
// Clock-edge and asynchronous-reset semantics on symbolic-width state.
//
// 2026 December 1
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/simcompare.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

class _Clocked extends Module {
  _Clocked(int w, int v) : super(definitionName: 'DependentClockEvents') {
    final a = addInput('a', Logic(width: w), width: w);
    final b = addInput('b', Logic(width: v), width: v);
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    final enable = addInput('enable', Logic());
    final data = [a, b].concat();
    addOutput('synchronous', width: w + v) <=
        flop(clk, data, reset: reset, en: enable);
    addOutput('asynchronous', width: w + v) <=
        flop(clk, data, reset: reset, en: enable, asyncReset: true);
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('a').width,
        'V': input('b').width
      }, widths: {
        input('a'): const LeanWidthExpr.parameter('W'),
        input('b'): const LeanWidthExpr.parameter('V')
      });
}

class _DualEdge extends Module {
  _DualEdge(int width) : super(definitionName: 'IndependentClockEvents') {
    final d = addInput('d', Logic(width: width), width: width);
    final ca = addInput('ca', Logic());
    final cb = addInput('cb', Logic());
    final reset = addInput('reset', Logic());
    final qa = addOutput('qa', width: width);
    final qb = addOutput('qb', width: width);
    Sequential(ca, [qa < d], reset: reset, asyncReset: true);
    Sequential.multi([], [qb < d],
        negedgeTriggers: [cb], reset: reset, asyncReset: true);
  }
}

class _IndependentPipeline extends Module {
  _IndependentPipeline(
      Logic data, List<Logic> clocks, Logic reset, List<Logic> enables)
      : super(definitionName: 'IndependentComputePipeline') {
    data = addInput('data', data, width: data.width);
    reset = addInput('reset', reset);
    for (var stage = 0; stage < 3; stage++) {
      final clock = addInput('clk$stage', clocks[stage]);
      final enable = addInput('en$stage', enables[stage]);
      final computed =
          switch (stage) { 0 => data + 1, 1 => ~data, _ => data * 3 };
      final q = addOutput('q$stage', width: data.width);
      q <= flop(clock, computed, reset: reset, asyncReset: true, en: enable);
      data = q;
    }
  }
}

String _independentProofs(LeanModel model) {
  final t = model.topName;
  final u =
      [...model.unfoldNames, '$t.stepIn', '$t.cycleIn', '$t.step'].join(', ');
  return '''
def $t.slots {w : Nat} (s : $t.State w) : List (BitVec w) := [s.q0, s.q1, s.q2]
def $t.functions {w : Nat} (i : Nat) (x : BitVec w) : BitVec w :=
  if i = 0 then x + 1#w else if i = 1 then ~~~x else x * 3#w
def $t.clocks {w : Nat} (i : $t.In w) (stage : Nat) : Bool :=
  if stage = 0 then i.clk0 == 1#1 else if stage = 1 then i.clk1 == 1#1
  else if stage = 2 then i.clk2 == 1#1 else false
def $t.previous {w : Nat} (s : $t.State w) (stage : Nat) : Bool :=
  if stage = 0 then s.previous_clk0 == 1#1 else if stage = 1 then s.previous_clk1 == 1#1
  else if stage = 2 then s.previous_clk2 == 1#1 else false
def $t.enables {w : Nat} (i : $t.In w) (stage : Nat) : Bool :=
  if stage = 0 then i.en0 == 1#1 else if stage = 1 then i.en1 == 1#1
  else if stage = 2 then i.en2 == 1#1 else false

def $t.eventState {w : Nat} (s : $t.State w) : ((Nat → Bool) × Bool) × List (BitVec w) :=
  (($t.previous s, s.previous_reset == 1#1), $t.slots s)
def $t.eventNext {w : Nat} (s : ((Nat → Bool) × Bool) × List (BitVec w)) (i : $t.In w) :=
  (($t.clocks i, i.reset == 1#1),
    Spec.pipelineEventNext s.2 i.data $t.functions ($t.clocks i) s.1.1
      ($t.enables i) (i.reset == 1#1) s.1.2 (fun _ => 0#w))

theorem ${t}_slots_binding {w : Nat} (s : $t.State w) (i : $t.In w) :
    $t.slots ($t.stepIn s i) = Spec.pipelineEventNext ($t.slots s) i.data
      $t.functions ($t.clocks i) ($t.previous s) ($t.enables i)
      (i.reset == 1#1) (s.previous_reset == 1#1) (fun _ => 0#w) := by
  cases s
  cases i
  bv1_cases <;> simp [$u, $t.slots, $t.functions, $t.clocks, $t.previous, $t.enables,
    Spec.pipelineEventNext]

theorem ${t}_history {w : Nat} (s : $t.State w) (i : $t.In w) :
    $t.previous ($t.stepIn s i) = $t.clocks i ∧
    ($t.stepIn s i).previous_reset = i.reset := by
  constructor
  · funext stage
    simp [$u, $t.previous, $t.clocks]
  · simp [$u]

theorem ${t}_event_binding {w : Nat} (s : $t.State w) (i : $t.In w) :
    $t.eventState ($t.stepIn s i) = $t.eventNext ($t.eventState s) i := by
  exact Prod.ext (Prod.ext (${t}_history s i).1 (congrArg (fun b => b == 1#1) (${t}_history s i).2))
    (${t}_slots_binding s i)

theorem ${t}_run {w : Nat} (s : $t.State w) (inputs : List ($t.In w)) :
    $t.eventState ($t.runState s inputs) =
      inputs.foldl $t.eventNext ($t.eventState s) := by
  exact Spec.runState_refines $t.stepIn $t.eventNext $t.eventState ${t}_event_binding s inputs

def $t.signal {w : Nat} (states : Nat → $t.State w) (inputs : Nat → $t.In w)
    (stage time : Nat) : BitVec w :=
  if stage = 0 then (inputs time).data else if stage = 1 then (states time).q0
  else if stage = 2 then (states time).q1 else (states time).q2
def $t.capture {w : Nat} (states : Nat → $t.State w) (inputs : Nat → $t.In w)
    (stage time : Nat) : Bool :=
  !$t.previous (states time) stage && $t.clocks (inputs time) stage && $t.enables (inputs time) stage

theorem ${t}_settles {w : Nat} (states : Nat → $t.State w) (inputs : Nat → $t.In w)
    (bounds : Nat → Nat) (start : Nat) (x : BitVec w)
    (steps : ∀ time, states (time + 1) = $t.stepIn (states time) (inputs time))
    (resetFree : ∀ time, (inputs time).reset = 0#1)
    (stable : ∀ time, start ≤ time → (inputs time).data = x)
    (response : ∀ stage, stage < 3 → ∀ time, start ≤ time →
      ∃ edge, time ≤ edge ∧ edge ≤ time + bounds stage ∧ $t.capture states inputs stage edge = true) :
    ∃ time, start ≤ time ∧ time ≤ start + Spec.pipelineEventDelay bounds 3 ∧
      ∀ u, time ≤ u → (states u).q2 = Spec.pipelineCompose $t.functions 3 x := by
  have evolution (stage : Nat) (hstage : stage < 3) (time : Nat) :
      $t.signal states inputs (stage + 1) (time + 1) =
        if $t.capture states inputs stage time then
          $t.functions stage ($t.signal states inputs stage time)
        else $t.signal states inputs (stage + 1) time := by
    have h := ${t}_slots_binding (states time) (inputs time)
    have next := congrArg (fun qs => qs[stage]!) h
    rcases (show stage = 0 ∨ stage = 1 ∨ stage = 2 by omega) with rfl | rfl | rfl
    all_goals
      simpa [steps, $t.signal, $t.capture, $t.slots, $t.functions, $t.clocks,
        $t.previous, $t.enables, Spec.pipelineEventNext, resetFree] using next
  simpa [$t.signal] using Spec.pipeline_independent_settles ($t.signal states inputs)
    ($t.capture states inputs) $t.functions bounds 3 start x evolution stable response

#kernel_checked Spec.pipelineEventNext_stage
#kernel_checked Spec.pipelineEventNext_assert
#kernel_checked Spec.pipeline_independent_settles
#kernel_checked Spec.pipelineEventDelay_uniform
#kernel_checked ${t}_slots_binding
#kernel_checked ${t}_history
#kernel_checked ${t}_event_binding
#kernel_checked ${t}_run
#kernel_checked ${t}_settles
''';
}

class _EventDelay extends Module {
  final int w;
  final int v;
  final bool encoded;

  _EventDelay(Logic clk, Logic reset, Logic data, this.w, this.v,
      {this.encoded = true})
      : super(
            definitionName: encoded ? 'EventEncodedDelay' : 'EventPlainDelay') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    data = addInput('data', data, width: data.width);
    final held = Logic(name: 'held', width: data.width);
    held <= flop(clk, encoded ? ~~data : data, reset: reset, asyncReset: true);
    addOutput('q', width: data.width) <= held;
  }

  LeanParameterization parameters({bool restricted = false}) =>
      LeanParameterization(values: {
        'W': w,
        'V': v
      }, widths: {
        input('data'): const LeanWidthExpr.parameter('W') +
            const LeanWidthExpr.parameter('V')
      }, constraints: [
        if (restricted)
          const LeanWidthExpr.parameter('W')
              .eq(const LeanWidthExpr.constant(65))
      ], widthEqualityProof: 'omega');
}

class _EventDelayHarness extends Module {
  late final _EventDelay child;
  _EventDelayHarness(int w, int v)
      : super(definitionName: 'EventContractHarness') {
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    final data = addInput('data', Logic(width: w + v), width: w + v);
    child = _EventDelay(clk, reset, data, w, v);
    addOutput('q', width: w + v) <= child.output('q');
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'width': child.w,
        'other': child.v
      }, widths: {
        input('data'): const LeanWidthExpr.parameter('width') +
            const LeanWidthExpr.parameter('other')
      }, children: {
        child: {
          'W': const LeanWidthExpr.parameter('width'),
          'V': const LeanWidthExpr.parameter('other')
        }
      });
}

LeanContract _eventContract({bool wrongHistory = false}) =>
    LeanContract.reference('EventDelay',
        appliesTo: (m) => m is _EventDelay,
        reference: (m) {
          final delay = m as _EventDelay;
          return _EventDelay(Logic(), Logic(), Logic(width: delay.w + delay.v),
              delay.w, delay.v,
              encoded: false);
        },
        stateMap: wrongHistory
            ? (_) => '{ held := s.held, previous_clk := ~~~s.previous_clk, '
                'previous_reset := s.previous_reset }'
            : null,
        proof: 'simp <;> rfl');

String _clockProofs(LeanModel model) {
  final t = model.topName;
  final unfold = model.unfoldNames.join(', ');
  return '''
theorem ${t}_capture {W V : Nat} (s : $t.State W V)
    (a : BitVec W) (b : BitVec V) (h : s.previous_clk = 0#1) :
    ($t.step s a b 1#1 0#1 1#1).synchronous = a ++ b ∧
    ($t.step s a b 1#1 0#1 1#1).asynchronous = a ++ b := by
  simp [$unfold, h]

theorem ${t}_hold {W V : Nat} (s : $t.State W V)
    (a : BitVec W) (b : BitVec V) (clk enable : BitVec 1)
    (h : s.previous_clk = clk) :
    ($t.step s a b clk 0#1 enable).synchronous = s.synchronous ∧
    ($t.step s a b clk 0#1 enable).asynchronous = s.asynchronous := by
  bv1_cases <;> simp_all [$unfold]

theorem ${t}_async_assert {W V : Nat} (s : $t.State W V)
    (a : BitVec W) (b : BitVec V) (enable : BitVec 1)
    (hc : s.previous_clk = 0#1) (hr : s.previous_reset = 0#1) :
    ($t.step s a b 0#1 1#1 enable).asynchronous = 0#(W + V) ∧
    ($t.step s a b 0#1 1#1 enable).synchronous = s.synchronous := by
  simp [$unfold, hc, hr]

theorem ${t}_async_release {W V : Nat} (s : $t.State W V)
    (a a' : BitVec W) (b b' : BitVec V)
    (enable enable' : BitVec 1)
    (hc : s.previous_clk = 0#1) (hr : s.previous_reset = 0#1) :
    ($t.step ($t.step s a b 0#1 1#1 enable)
      a' b' 0#1 0#1 enable').asynchronous = 0#(W + V) := by
  simp [$unfold, hc, hr]

theorem ${t}_reset_priority {W V : Nat} (s : $t.State W V)
    (a : BitVec W) (b : BitVec V) (enable : BitVec 1)
    (h : s.previous_clk = 0#1) :
    ($t.step s a b 1#1 1#1 enable).synchronous = 0#(W + V) ∧
    ($t.step s a b 1#1 1#1 enable).asynchronous = 0#(W + V) := by
  simp [$unfold, h]
#kernel_checked ${t}_capture
#kernel_checked ${t}_hold
#kernel_checked ${t}_async_assert
#kernel_checked ${t}_async_release
#kernel_checked ${t}_reset_priority
''';
}

Future<String> _eventGuards(LeanModel model, List<Vector> vectors) async {
  final dut = model.top;
  final inputs = <String, dynamic>{};
  for (final vector in vectors) {
    inputs.addAll(vector.inputValues);
    model.addVector({
      for (final entry in dut.inputs.entries)
        entry.key: LogicValue.of(inputs[entry.key], width: entry.value.width)
    }, {
      for (final entry in dut.outputs.entries)
        entry.key: vector.expectedOutputValues.containsKey(entry.key)
            ? LogicValue.of(vector.expectedOutputValues[entry.key],
                width: entry.value.width)
            : LogicValue.filled(entry.value.width, LogicValue.x)
    });
  }
  await SimCompare.checkFunctionalVector(dut, vectors);
  expectSystemVerilogAgrees(model);
  return model.vectorGuards();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // All current and previous trigger levels are universally quantified.
  // A state map that corrupts clock history must not receive a certificate.
  test('symbolic event contracts preserve reset and trigger history', () async {
    final hardware = await leanModelOf(_EventDelayHarness(65, 8),
        synthesizer: LeanSynthesizer(
            eventDriven: true,
            parameterization: (m) => switch (m) {
                  _EventDelay() => m.parameters(),
                  _EventDelayHarness() => m.parameters(),
                  _ => null
                }));
    final abstracted = await hardware.abstracted([_eventContract()]);
    final checks = LeanChecks()
      ..add(
          hardware,
          '${abstracted.linkCheck}\n'
          '#kernel_checked ${hardware.topName}_is_${abstracted.topName}',
          others: [abstracted]);
    for (final obligation in abstracted.contractObligations) {
      final impl = obligation.model.topName;
      final ref = obligation.others.single.topName;
      final valid = '(by have := hvalid; '
          'simp only [$impl.Valid, $ref.Valid] at *; omega)';
      checks.add(
          obligation.model,
          '''
${obligation.body}
theorem ${impl}_arbitrary_events {W V : Nat} (hvalid : $impl.Valid W V)
    (s : $impl.State W V) (inputs : List ($impl.In W V)) :
    ${impl}_corresponds ($impl.runState hvalid s inputs) =
      inputs.foldl (fun rs i =>
        $ref.step $valid rs i.clk i.reset i.data) (${impl}_corresponds s) := by
  exact Spec.runState_refines ($impl.stepIn hvalid)
    (fun rs i => $ref.step $valid rs i.clk i.reset i.data)
    ${impl}_corresponds
    (fun s i => by
      simpa only [$impl.stepIn, $impl.cycleIn, $ref.step] using
        (${impl}_meets_EventDelay hvalid s i.clk i.reset i.data).2) s inputs
#kernel_checked ${impl}_meets_EventDelay
#kernel_checked ${impl}_arbitrary_events
''',
          others: obligation.others,
          imports: const ['Rohd.Spec.Sequential']);
    }
    final t = abstracted.topName;
    final inst = abstracted.instanceNameOf(
        hardware.top.subModules.firstWhere((m) => m is _EventDelay));
    checks.add(abstracted, '''
theorem ${t}_capture {width other : Nat}
    (h : $t.Valid width other) (s : $t.State width other)
    (data : BitVec (width + other))
    (hc : s.$inst.previous_clk = 0#1) :
    ($t.step h s 1#1 0#1 data).$inst.held = data := by
  simp [${abstracted.unfoldNames.join(', ')}, hc]
#kernel_checked ${t}_capture
''');
    await checks.run();

    final broken =
        await hardware.abstracted([_eventContract(wrongHistory: true)]);
    final rejected = await (LeanChecks()..addContractChecks(broken)).build();
    expect(rejected, isNotNull);
    expect(rejected!.exitCode, isNot(0),
        reason: 'Matching register data without clock history is unsound.');

    final restrictedHardware = await leanModelOf(_EventDelayHarness(65, 8),
        synthesizer: LeanSynthesizer(
            eventDriven: true,
            parameterization: (m) => switch (m) {
                  _EventDelay() => m.parameters(restricted: !m.encoded),
                  _EventDelayHarness() => m.parameters(),
                  _ => null
                }));
    final restricted = await restrictedHardware.abstracted([_eventContract()]);
    final invalidRegion =
        await (LeanChecks()..addContractChecks(restricted)).build();
    expect(invalidRegion, isNotNull);
    expect(invalidRegion!.exitCode, isNot(0),
        reason: 'The seed may satisfy a narrower reference region, '
            'but the symbolic implementation region must imply it.');
  });

  // The trace changes payload while clocks are held high/low and asserts
  // and releases async reset between edges, without changing data at an edge.
  test('dependent registers distinguish clock events and async reset events',
      () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final (w, v) in [(1, 2), (8, 4), (65, 64)]) {
      final dut = _Clocked(w, v);
      final model = await leanModelOf(dut,
          synthesizer: LeanSynthesizer(
              eventDriven: true,
              plainLocals: true,
              parameterization: (m) => (m as _Clocked).parameters()));
      hashes.add(model.topDefinition.contentHash);
      checks.add(model, _clockProofs(model));
      final data = BigInt.one << v;
      final vectors = [
        Vector({'a': 1, 'b': 0, 'clk': 0, 'reset': 0, 'enable': 1}, {}),
        Vector({'reset': 1}, {'asynchronous': 0}),
        Vector({'clk': 1}, {'synchronous': 0, 'asynchronous': 0}),
        Vector({'clk': 0}, {'synchronous': 0, 'asynchronous': 0}),
        Vector({'reset': 0}, {'synchronous': 0, 'asynchronous': 0}),
        Vector({'clk': 1}, {'synchronous': data, 'asynchronous': data}),
        Vector({'a': 0, 'b': 1}, {'synchronous': data, 'asynchronous': data}),
        Vector({'clk': 0}, {'synchronous': data, 'asynchronous': data}),
        Vector({'reset': 1}, {'synchronous': data, 'asynchronous': 0}),
        Vector({'reset': 0}, {'synchronous': data, 'asynchronous': 0}),
        Vector({'clk': 1}, {'synchronous': 1, 'asynchronous': 1}),
      ];
      checks.add(model, await _eventGuards(model, vectors), suffix: 'Events');
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  // Separate registers respond to different clocks and opposite polarities.
  test('independent positive and negative clock edges update only their state',
      () async {
    final model = await leanModelOf(_DualEdge(65),
        synthesizer: LeanSynthesizer(eventDriven: true, genericWidths: true));
    final t = model.topName;
    final u = model.unfoldNames.join(', ');
    final checks = LeanChecks()
      ..add(model, '''
theorem ${t}_positive {w : Nat} (s : $t.State w) (d : BitVec w)
    (ha : s.previous_ca = 0#1) (hb : s.previous_cb = 0#1) :
    ($t.step s d 1#1 0#1 0#1).qa = d ∧
    ($t.step s d 1#1 0#1 0#1).qb = s.qb := by simp [$u, ha, hb]

theorem ${t}_negative {w : Nat} (s : $t.State w) (d : BitVec w)
    (ha : s.previous_ca = 0#1) (hb : s.previous_cb = 1#1) :
    ($t.step s d 0#1 0#1 0#1).qa = s.qa ∧
    ($t.step s d 0#1 0#1 0#1).qb = d := by simp [$u, ha, hb]
#kernel_checked ${t}_positive
#kernel_checked ${t}_negative
''')
      ..add(
          model,
          await _eventGuards(model, [
            Vector({'d': 3, 'ca': 0, 'cb': 0, 'reset': 0}, {}),
            Vector({'reset': 1}, {'qa': 0, 'qb': 0}),
            Vector({'reset': 0}, {'qa': 0, 'qb': 0}),
            Vector({'cb': 1}, {'qa': 0, 'qb': 0}),
            Vector({'ca': 1}, {'qa': 3, 'qb': 0}),
            Vector({'d': 4}, {'qa': 3, 'qb': 0}),
            Vector({'cb': 0}, {'qa': 3, 'qb': 4}),
            Vector({'ca': 0}, {'qa': 3, 'qb': 4}),
            Vector({'d': 7}, {'qa': 3, 'qb': 4}),
            Vector({'cb': 1}, {'qa': 3, 'qb': 4}),
            Vector({'ca': 1}, {'qa': 7, 'qb': 4}),
            Vector({'reset': 1}, {'qa': 0, 'qb': 0}),
            Vector({'reset': 0}, {'qa': 0, 'qb': 0}),
          ]),
          suffix: 'Events');
    await checks.run();
  });

  // Stage clocks may run out of order or simultaneously. Only a held input
  // and bounded enabled captures imply settling, not FIFO transaction safety.
  test('independently clocked computations compose after stable captures',
      () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final width in [2, 8, 65]) {
      final model = await leanModelOf(
          _IndependentPipeline(
              Logic(width: width),
              List.generate(3, (_) => Logic()),
              Logic(),
              List.generate(3, (_) => Logic())),
          synthesizer: LeanSynthesizer(eventDriven: true, genericWidths: true));
      hashes.add(model.topDefinition.contentHash);
      if (width == 2) {
        checks.add(model, _independentProofs(model),
            imports: const ['Rohd.Spec.Sequential']);
      }
      if (width == 8) {
        checks.add(
            model,
            await _eventGuards(model, [
              Vector({
                'data': 5,
                'reset': 0,
                'clk0': 0,
                'clk1': 0,
                'clk2': 0,
                'en0': 1,
                'en1': 1,
                'en2': 1
              }, {}),
              Vector({'reset': 1}, {'q0': 0, 'q1': 0, 'q2': 0}),
              Vector({'reset': 0}, {'q0': 0, 'q1': 0, 'q2': 0}),
              Vector({'clk2': 1}, {'q0': 0, 'q1': 0, 'q2': 0}),
              Vector({'clk1': 1}, {'q0': 0, 'q1': 255, 'q2': 0}),
              Vector({'clk0': 1}, {'q0': 6, 'q1': 255, 'q2': 0}),
              Vector({'data': 9}, {'q0': 6, 'q1': 255, 'q2': 0}),
              Vector({'clk1': 0}, {'q0': 6, 'q1': 255, 'q2': 0}),
              Vector({'clk1': 1}, {'q0': 6, 'q1': 249, 'q2': 0}),
              Vector({'clk2': 0, 'en2': 0}, {'q0': 6, 'q1': 249, 'q2': 0}),
              Vector({'clk2': 1}, {'q0': 6, 'q1': 249, 'q2': 0}),
              Vector({'clk2': 0, 'en2': 1}, {'q0': 6, 'q1': 249, 'q2': 0}),
              Vector({'clk2': 1}, {'q0': 6, 'q1': 249, 'q2': 235}),
              Vector({'reset': 1}, {'q0': 0, 'q1': 0, 'q2': 0}),
              Vector({'reset': 0, 'data': 5}, {'q0': 0, 'q1': 0, 'q2': 0}),
              Vector({'clk0': 0, 'clk1': 0, 'clk2': 0},
                  {'q0': 0, 'q1': 0, 'q2': 0}),
              Vector({'clk0': 1, 'clk1': 1, 'clk2': 1},
                  {'q0': 6, 'q1': 255, 'q2': 0}),
              Vector({'clk0': 0, 'clk1': 0, 'clk2': 0},
                  {'q0': 6, 'q1': 255, 'q2': 0}),
              Vector({'clk0': 1, 'clk1': 1, 'clk2': 1},
                  {'q0': 6, 'q1': 249, 'q2': 253}),
              Vector({'clk0': 0, 'clk1': 0, 'clk2': 0},
                  {'q0': 6, 'q1': 249, 'q2': 253}),
              Vector({'clk0': 1, 'clk1': 1, 'clk2': 1},
                  {'q0': 6, 'q1': 249, 'q2': 235}),
            ]),
            suffix: 'IndependentEvents');
      }
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();

    final nested = await leanDutModel('IndependentPipelineHarness', {
      'data': 8,
      'reset': 1,
      for (var stage = 0; stage < 3; stage++) ...{'clk$stage': 1, 'en$stage': 1}
    }, (i) {
      final child = _IndependentPipeline(
          i['data']!,
          [for (var stage = 0; stage < 3; stage++) i['clk$stage']!],
          i['reset']!,
          [for (var stage = 0; stage < 3; stage++) i['en$stage']!]);
      return {
        for (var stage = 0; stage < 3; stage++)
          'q$stage': child.output('q$stage')
      };
    }, synthesizer: LeanSynthesizer(eventDriven: true, genericWidths: true));
    expect(
        nested.top.dumpSystemVerilog(), contains('IndependentComputePipeline'));
  });

  test('derived clocks are rejected instead of approximated', () async {
    for (final fourState in [false, true]) {
      for (final inverted in [false, true]) {
        for (final procedural in [false, true]) {
          await expectLater(
              leanDutModel(
                  'DerivedClock', {'clk': 1, 'enable': 1, 'reset': 1, 'd': 8},
                  (i) {
                final clock = inverted ? ~i['clk']! : i['clk']! & i['enable']!;
                if (!procedural) {
                  return {
                    'q': flop(clock, i['d']!,
                        reset: i['reset'], asyncReset: true)
                  };
                }
                final q = Logic(width: 8);
                Sequential(clock, [q < i['d']],
                    reset: i['reset'], asyncReset: true);
                return {'q': q};
              },
                  synthesizer:
                      LeanSynthesizer(eventDriven: true, fourState: fourState)),
              throwsA(isA<LeanSynthesisException>().having(
                  (error) => error.toString(),
                  'diagnostic',
                  contains('connect directly'))));
        }
      }
    }
  });

  // Sampled steps cannot recover the history of a changing async reset value.
  test('dynamic asynchronous reset values require event history', () async {
    for (final fourState in [false, true]) {
      for (final procedural in [false, true]) {
        await expectLater(
            leanDutModel(
                'DynamicAsync', {'clk': 1, 'reset': 1, 'd': 8, 'rv': 8}, (i) {
              if (!procedural) {
                return {
                  'q': flop(i['clk']!, i['d']!,
                      reset: i['reset'], asyncReset: true, resetValue: i['rv'])
                };
              }
              final q = Logic(width: 8);
              Sequential(i['clk']!, [q < i['d']],
                  reset: i['reset'],
                  asyncReset: true,
                  resetValues: {q: i['rv']});
              return {'q': q};
            }, synthesizer: LeanSynthesizer(fourState: fourState)),
            throwsA(isA<LeanSynthesisException>().having(
                (error) => error.toString(),
                'diagnostic',
                contains('eventDriven: true'))));
      }
    }
  });

  test('physical state capture cannot silently omit event history', () async {
    for (final fourState in [false, true]) {
      final model = await leanModelOf(_DualEdge(8),
          synthesizer:
              LeanSynthesizer(eventDriven: true, fourState: fourState));
      expect(
          () => model.stateBits,
          throwsA(isA<LeanSynthesisException>().having(
              (error) => error.toString(),
              'diagnostic',
              contains('event history'))));
    }
  });
}
