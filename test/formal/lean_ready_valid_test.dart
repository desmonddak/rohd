// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_ready_valid_test.dart
// Endpoint compatibility and symbolic elastic-pipeline safety and progress.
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

Logic _stageValue(Logic data, int stage) =>
    switch (stage) { 0 => data + 1, 1 => ~data, _ => data * 3 };

int _expectedResult(int data, int depth, {required bool computed}) {
  var result = data;
  if (computed) {
    for (var stage = 0; stage < depth; stage++) {
      result = switch (stage) {
        0 => (result + 1) & 0xff,
        1 => (~result) & 0xff,
        _ => (result * 3) & 0xff
      };
    }
  }
  return result;
}

Map<String, Logic> _pipeline(Map<String, Logic> i, int depth,
    {bool computed = false, bool asyncReset = false}) {
  final pipe = ReadyValidPipeline(i['clk']!, i['validIn']!, i['readyOut']!,
      stages: [
        for (var stage = 0; stage < depth; stage++)
          (p) => [
                if (computed)
                  p.get(i['data']!) < _stageValue(p.get(i['data']!), stage)
              ]
      ],
      signals: [i['data']!],
      reset: i['reset'],
      asyncReset: asyncReset);
  return {
    'dataOut': pipe.get(i['data']!),
    'validOut': pipe.validPipeOut,
    'readyIn': pipe.readyPipeIn
  };
}

Future<LeanModel> _model(int depth, int width,
        {Logic? clock,
        bool computed = false,
        bool eventDriven = false,
        bool asyncReset = false}) =>
    leanDutModel(
        '${asyncReset ? 'Async' : ''}${computed ? 'Computed' : ''}'
        'ElasticPipeline$depth',
        {'clk': 1, 'reset': 1, 'validIn': 1, 'readyOut': 1, 'data': width},
        (i) => _pipeline(i, depth, computed: computed, asyncReset: asyncReset),
        signals: {if (clock != null) 'clk': clock},
        synthesizer:
            LeanSynthesizer(genericWidths: true, eventDriven: eventDriven));

String _binding(LeanModel model, int depth,
    {bool computed = false,
    bool wrongOrder = false,
    bool eventDriven = false,
    bool asyncReset = false}) {
  final t = model.topName;
  final elements = model.topDefinition.result.modelStateElements;
  String field(String signal, int stage) => elements.entries
      .singleWhere((e) =>
          e.value is Logic &&
          (e.value as Logic).name == '${signal}_stage${stage}_i')
      .key;
  String slot(int stage) {
    final valid = field('validIn', stage);
    final data = field('data', stage);
    return 'if s.$valid = 1#1 then some s.$data else none';
  }

  final slots =
      [for (var stage = 1; stage <= depth; stage++) slot(stage)].join(', ');
  final definitions = [
    ...model.unfoldNames,
    '$t.slots',
    '$t.offer',
    'Spec.rvReady',
    'Spec.rvOutput',
    'Spec.rvNext',
    'Spec.rvStep',
    '$t.inputOffer',
    if (asyncReset) '$t.visibleSlots',
    if (computed) ...[
      '$t.rawSlots',
      '$t.functions',
      'Spec.rvComplete',
      'Spec.pipelineCompose'
    ]
  ].join(', ');
  final slotDefinitions = computed
      ? '''
def $t.rawSlots {w : Nat} (s : $t.State w) : List (Option (BitVec w)) :=
  [$slots]

def $t.functions {w : Nat} (i : Nat) (data : BitVec w) : BitVec w :=
  ${wrongOrder ? 'if i = 0 then ~~~data else if i = 1 then data + 1#w' : 'if i = 0 then data + 1#w else if i = 1 then ~~~data'} else data * 3#w

def $t.slots {w : Nat} (s : $t.State w) : List (Option (BitVec w)) :=
  Spec.rvComplete ($t.rawSlots s) $t.functions
'''
      : '''
def $t.slots {w : Nat} (s : $t.State w) : List (Option (BitVec w)) :=
  [$slots]
''';
  final binding = '''
$slotDefinitions

def $t.offer {w : Nat} (valid : BitVec 1) (data : BitVec w) : Option (BitVec w) :=
  if valid = 1#1 then some data else none

def $t.inputOffer {w : Nat} (valid : BitVec 1) (data : BitVec w) : Option (BitVec w) :=
  $t.offer valid ${computed ? '(Spec.pipelineCompose $t.functions $depth data)' : 'data'}

${asyncReset ? '''
def $t.visibleSlots {w : Nat} (s : $t.State w) (reset : BitVec 1) : List (Option (BitVec w)) :=
  if reset = 1#1 then List.replicate $depth none else $t.slots s
''' : ''}

theorem ${t}_binding {w : Nat} (s : $t.State w)
    (clk reset validIn readyOut : BitVec 1) (data : BitVec w) :
    (($t.out s clk reset validIn readyOut data).readyIn == 1#1) =
        Spec.rvReady (${asyncReset ? '$t.visibleSlots s reset' : '$t.slots s'}) (readyOut == 1#1) ∧
    $t.offer ($t.out s clk reset validIn readyOut data).validOut
        ($t.out s clk reset validIn readyOut data).dataOut =
      Spec.rvOutput (${asyncReset ? '$t.visibleSlots s reset' : '$t.slots s'}) ($t.inputOffer validIn data) ∧
    $t.slots ($t.step s clk reset validIn readyOut data) =
      ${eventDriven ? 'if (s.previous_clk = 0#1 ∧ clk = 1#1) ${asyncReset ? '∨ (s.previous_reset = 0#1 ∧ reset = 1#1)' : ''} then' : ''}
      Spec.rvNext ($t.slots s) ($t.inputOffer validIn data)
        (readyOut == 1#1) (reset == 1#1) ${eventDriven ? 'else $t.slots s' : ''} := by
  cases s
  bv1_cases <;> simp [$definitions]
''';
  if (eventDriven) {
    final claims =
        _eventClaims(model, depth, computed: computed, asyncReset: asyncReset);
    return '$binding$claims';
  }
  return '''
$binding

theorem ${t}_run {w : Nat} (s : $t.State w) (inputs : List ($t.In w)) :
    $t.slots ($t.runState s inputs) =
      inputs.foldl (fun qs i =>
        Spec.rvNext qs ($t.inputOffer i.validIn i.data) (i.readyOut == 1#1)
          (i.reset == 1#1)) ($t.slots s) := by
  apply Spec.runState_refines $t.stepIn _ $t.slots _ s inputs
  intro s i
  simpa only [$t.stepIn, $t.cycleIn, $t.step] using
    (${t}_binding s i.clk i.reset i.validIn i.readyOut i.data).2.2

theorem ${t}_evolves {w : Nat} (states : Nat → $t.State w)
    (inputs : Nat → $t.In w)
    (steps : ∀ k, states (k + 1) = $t.stepIn (states k) (inputs k))
    (resetFree : ∀ k, (inputs k).reset = 0#1) :
    ∀ k, $t.slots (states (k + 1)) =
      Spec.rvStep ($t.slots (states k))
        ($t.inputOffer (inputs k).validIn (inputs k).data)
        ((inputs k).readyOut == 1#1) := by
  intro k
  rw [steps]
  have h := (${t}_binding (states k) (inputs k).clk (inputs k).reset
    (inputs k).validIn (inputs k).readyOut (inputs k).data).2.2
  simpa [$t.stepIn, $t.cycleIn, $t.step, Spec.rvNext, resetFree] using h

theorem ${t}_delivery {w : Nat} (states : Nat → $t.State w)
    (inputs : Nat → $t.In w) (start index : Nat) (x : BitVec w)
    (steps : ∀ k, states (k + 1) = $t.stepIn (states k) (inputs k))
    (resetFree : ∀ k, (inputs k).reset = 0#1)
    (fair : Spec.RecursFrom start (fun k => (inputs k).readyOut = 1#1))
    (stored : ($t.slots (states start))[index]? = some (some x)) :
    ∃ k, start ≤ k ∧
      $t.offer ($t.out (states k) (inputs k).clk (inputs k).reset
          (inputs k).validIn (inputs k).readyOut (inputs k).data).validOut
        ($t.out (states k) (inputs k).clk (inputs k).reset
          (inputs k).validIn (inputs k).readyOut (inputs k).data).dataOut = some x ∧
      (inputs k).readyOut = 1#1 := by
  obtain ⟨k, hk, hout, hr⟩ := Spec.rv_stored_progress
    (fun k => $t.slots (states k))
    (fun k => $t.inputOffer (inputs k).validIn (inputs k).data)
    (fun k => (inputs k).readyOut == 1#1)
    (depth := $depth) (fun _ => rfl) (${t}_evolves states inputs steps resetFree)
    (by simpa only [beq_iff_eq] using fair) stored
  refine ⟨k, hk, ?_, by simpa using hr⟩
  rw [(${t}_binding (states k) (inputs k).clk (inputs k).reset
    (inputs k).validIn (inputs k).readyOut (inputs k).data).2.1]
  exact hout

def $t.offeredOut {w : Nat} (s : $t.State w) (i : $t.In w) : Option (BitVec w) :=
  $t.offer ($t.out s i.clk i.reset i.validIn i.readyOut i.data).validOut
    ($t.out s i.clk i.reset i.validIn i.readyOut i.data).dataOut

theorem ${t}_buffered_waiting {w : Nat} (states : Nat → $t.State w)
    (inputs : Nat → $t.In w) (start : Nat)
    (steps : ∀ k, states (k + 1) = $t.stepIn (states k) (inputs k))
    (resetFree : ∀ k, (inputs k).reset = 0#1)
    (holds : (Spec.rvUpstreamTrace (fun k => $t.slots (states k))
      (fun k => $t.inputOffer (inputs k).validIn (inputs k).data)
      (fun k => (inputs k).readyOut == 1#1)).HoldsOffer)
    (source : (Spec.rvUpstreamTrace (fun k => $t.slots (states k))
      (fun k => $t.inputOffer (inputs k).validIn (inputs k).data)
      (fun k => (inputs k).readyOut == 1#1)).SourceResponds .waitForReady start)
    (sink : ∀ k, start ≤ k → ∀ x, $t.offeredOut (states k) (inputs k) = some x →
      Spec.EventuallyFrom k (fun u => (inputs u).readyOut = 1#1)) :
    ∃ a d x, start ≤ a ∧ a < d ∧
      $t.inputOffer (inputs a).validIn (inputs a).data = some x ∧
      ($t.out (states a) (inputs a).clk (inputs a).reset (inputs a).validIn
        (inputs a).readyOut (inputs a).data).readyIn = 1#1 ∧
      $t.offeredOut (states d) (inputs d) = some x ∧ (inputs d).readyOut = 1#1 := by
  have outEq (k : Nat) : $t.offeredOut (states k) (inputs k) =
      Spec.rvOutput ($t.slots (states k))
        ($t.inputOffer (inputs k).validIn (inputs k).data) :=
    (${t}_binding (states k) (inputs k).clk (inputs k).reset
      (inputs k).validIn (inputs k).readyOut (inputs k).data).2.1
  obtain ⟨a, d, x, ha, had, hin, hr, hout, hd⟩ :=
    Spec.rv_buffered_waiting_progress (fun k => $t.slots (states k))
      (fun k => $t.inputOffer (inputs k).validIn (inputs k).data)
      (fun k => (inputs k).readyOut == 1#1)
      (depth := $depth) (fun _ => rfl) (by decide)
      (${t}_evolves states inputs steps resetFree) holds source
      (fun k hk x hx => by
        have h := sink k hk x ((outEq k).trans hx)
        simpa only [beq_iff_eq] using h)
  refine ⟨a, d, x, ha, had, hin, ?_, (outEq d).trans hout, by simpa using hd⟩
  have h := (${t}_binding (states a) (inputs a).clk (inputs a).reset
    (inputs a).validIn (inputs a).readyOut (inputs a).data).1
  rw [← h] at hr
  simpa using hr
#kernel_checked ${t}_binding
#kernel_checked ${t}_run
#kernel_checked ${t}_delivery
#kernel_checked ${t}_buffered_waiting
#kernel_checked Spec.rv_compatible_progress
#kernel_checked Spec.rv_compatibility_exact
#kernel_checked Spec.rv_offer_progress
#kernel_checked Spec.rv_circular_wait_deadlock
#kernel_checked Spec.rvRun_conservation
#kernel_checked Spec.rv_output_stable
#kernel_checked Spec.rv_accepted_progress
#kernel_checked Spec.rv_ready_fair
#kernel_checked Spec.rv_stored_progress_responsive
#kernel_checked Spec.rv_buffered_waiting_progress
#kernel_checked Spec.rv_reset_flush
#kernel_checked Spec.rvComputeStep_refines
#kernel_checked Spec.rvComputeNext_refines
#kernel_checked Spec.rvCompute_output_stable
#kernel_checked Spec.rvComputeRun_conservation
#kernel_checked Spec.rvCompute_accepted_progress
#kernel_checked Spec.rvCompute_buffered_waiting_progress
#kernel_checked Spec.rv_ready_within
#kernel_checked Spec.rv_head_deadline
#kernel_checked Spec.rv_accepted_deadline
#kernel_checked Spec.rvCompute_accepted_deadline
#kernel_checked Spec.rv_compatible_deadline
#kernel_checked Spec.rv_buffered_deadline
#kernel_checked Spec.rvCompute_buffered_deadline
${_acceptedDeliveryClaim(model, depth, bounded: true, computed: computed)}
${computed ? _computedClaims(model, depth) : ''}
''';
}

String _eventClaims(LeanModel model, int depth,
    {required bool computed, bool asyncReset = false}) {
  final t = model.topName;
  final definitions = model.unfoldNames.join(', ');
  final next = asyncReset ? 'rvAsyncEventNext' : 'rvEventNext';
  final eventState = asyncReset
      ? '((s.previous_clk == 1#1, s.previous_reset == 1#1), $t.slots s)'
      : '(s.previous_clk == 1#1, $t.slots s)';
  return '''
def $t.eventState {w : Nat} (s : $t.State w) : ${asyncReset ? '(Bool × Bool)' : 'Bool'} × List (Option (BitVec w)) :=
  $eventState

def $t.eventInput {w : Nat} (i : $t.In w) : Spec.RVEvent (BitVec w) :=
  ⟨i.clk == 1#1, i.reset == 1#1, $t.inputOffer i.validIn i.data, i.readyOut == 1#1⟩

def $t.offeredOut {w : Nat} (s : $t.State w) (i : $t.In w) : Option (BitVec w) :=
  $t.offer ($t.out s i.clk i.reset i.validIn i.readyOut i.data).validOut
    ($t.out s i.clk i.reset i.validIn i.readyOut i.data).dataOut

theorem ${t}_bit_low (b : BitVec 1) : (b == 1#1) = false ↔ b = 0#1 := by
  bv1_cases <;> decide

theorem ${t}_history {w : Nat} (s : $t.State w)
    (clk reset validIn readyOut : BitVec 1) (data : BitVec w) :
    ($t.step s clk reset validIn readyOut data).previous_clk = clk := by
  simp [$definitions]

${asyncReset ? '''
theorem ${t}_reset_history {w : Nat} (s : $t.State w)
    (clk reset validIn readyOut : BitVec 1) (data : BitVec w) :
    ($t.step s clk reset validIn readyOut data).previous_reset = reset := by
  simp [$definitions]
''' : ''}

theorem ${t}_event_binding {w : Nat} (s : $t.State w) (i : $t.In w) :
    $t.eventState ($t.stepIn s i) = Spec.$next ($t.eventState s) ($t.eventInput i) := by
  apply Prod.ext
${asyncReset ? '''
  · change (($t.step s i.clk i.reset i.validIn i.readyOut i.data).previous_clk == 1#1,
      ($t.step s i.clk i.reset i.validIn i.readyOut i.data).previous_reset == 1#1) =
        (i.clk == 1#1, i.reset == 1#1)
    rw [${t}_history, ${t}_reset_history]
''' : '''
  · change (($t.step s i.clk i.reset i.validIn i.readyOut i.data).previous_clk == 1#1) = (i.clk == 1#1)
    rw [${t}_history]
'''}
  · change $t.slots ($t.step s i.clk i.reset i.validIn i.readyOut i.data) =
      if ((s.previous_clk == 1#1) = false ∧ (i.clk == 1#1) = true)
        ${asyncReset ? '∨ ((s.previous_reset == 1#1) = false ∧ (i.reset == 1#1) = true)' : ''} then
        Spec.rvNext ($t.slots s) ($t.inputOffer i.validIn i.data) (i.readyOut == 1#1) (i.reset == 1#1)
      else $t.slots s
    simpa only [${t}_bit_low, beq_iff_eq] using
      (${t}_binding s i.clk i.reset i.validIn i.readyOut i.data).2.2

theorem ${t}_event_run {w : Nat} (s : $t.State w) (inputs : List ($t.In w)) :
    $t.eventState ($t.runState s inputs) =
      inputs.foldl (fun qs i => Spec.$next qs ($t.eventInput i)) ($t.eventState s) := by
  exact Spec.runState_refines $t.stepIn _ $t.eventState ${t}_event_binding s inputs

theorem ${t}_no_edge_hold {w : Nat} (s : $t.State w)
    (clk reset validIn readyOut : BitVec 1) (data : BitVec w)
    (noEdge : ¬((s.previous_clk = 0#1 ∧ clk = 1#1)
      ${asyncReset ? '∨ (s.previous_reset = 0#1 ∧ reset = 1#1)' : ''})) :
    $t.slots ($t.step s clk reset validIn readyOut data) = $t.slots s := by
  simpa [noEdge] using (${t}_binding s clk reset validIn readyOut data).2.2

theorem ${t}_edge_reset {w : Nat} (s : $t.State w)
    (validIn readyOut : BitVec 1) (data : BitVec w) (history : s.previous_clk = 0#1) :
    $t.slots ($t.step s 1#1 1#1 validIn readyOut data) = List.replicate $depth none := by
  simpa [history, Spec.rvNext, List.map_const', $t.slots, ${computed ? '$t.rawSlots,' : ''} Spec.rvComplete_length] using
    (${t}_binding s 1#1 1#1 validIn readyOut data).2.2

${asyncReset ? '''
theorem ${t}_async_assert {w : Nat} (s : $t.State w)
    (clk validIn readyOut : BitVec 1) (data : BitVec w) (history : s.previous_reset = 0#1) :
    $t.slots ($t.step s clk 1#1 validIn readyOut data) = List.replicate $depth none := by
  simpa [history, Spec.rvNext, List.map_const', $t.slots, ${computed ? '$t.rawSlots,' : ''} Spec.rvComplete_length] using
    (${t}_binding s clk 1#1 validIn readyOut data).2.2

theorem ${t}_async_release {w : Nat} (s : $t.State w)
    (clk validIn readyOut validIn' readyOut' : BitVec 1) (data data' : BitVec w)
    (history : s.previous_reset = 0#1) :
    $t.slots ($t.step ($t.step s clk 1#1 validIn readyOut data) clk 0#1 validIn' readyOut' data') =
      List.replicate $depth none := by
  rw [${t}_no_edge_hold]
  · exact ${t}_async_assert s clk validIn readyOut data history
  · simp only [${t}_history, ${t}_reset_history]
    bv1_cases <;> decide
#kernel_checked Spec.rvAsyncObserve_reset
#kernel_checked Spec.rvAsyncEventNext_assert
#kernel_checked Spec.rvAsyncEventNext_release
#kernel_checked ${t}_reset_history
#kernel_checked ${t}_async_assert
#kernel_checked ${t}_async_release
''' : ''}

theorem ${t}_event_deadline {w : Nat} (states : Nat → $t.State w)
    (inputs : Nat → $t.In w) (sample : Nat → Nat) (start bound : Nat) (x : BitVec w)
    (steps : ∀ t, states (t + 1) = $t.stepIn (states t) (inputs t))
    (increasing : ∀ n, sample n < sample (n + 1))
    (active : ∀ n, (states (sample n)).previous_clk = 0#1 ∧ (inputs (sample n)).clk = 1#1)
    (complete : ∀ n t, sample n < t → t < sample (n + 1) →
      ¬((states t).previous_clk = 0#1 ∧ (inputs t).clk = 1#1))
    (resetFree : ${asyncReset ? '∀ t, (inputs t).reset = 0#1' : '∀ n, (inputs (sample n)).reset = 0#1'})
    (valid : (inputs (sample start)).validIn = 1#1)
    (payload : (inputs (sample start)).data = x)
    (accept : ($t.out (states (sample start)) (inputs (sample start)).clk
      (inputs (sample start)).reset (inputs (sample start)).validIn
      (inputs (sample start)).readyOut (inputs (sample start)).data).readyIn = 1#1)
    (sink : ∀ n, start ≤ n → ∀ y, $t.offeredOut (states (sample n)) (inputs (sample n)) = some y →
      Spec.Within n bound (fun k => (inputs (sample k)).readyOut = 1#1)) :
    ∃ n, start < n ∧ n ≤ start + $depth * (bound + 1) ∧
      $t.offeredOut (states (sample n)) (inputs (sample n)) = $t.inputOffer 1#1 x ∧
      (inputs (sample n)).readyOut = 1#1 := by
  have output (n : Nat) : $t.offeredOut (states (sample n)) (inputs (sample n)) =
      Spec.rvOutput ($t.slots (states (sample n)))
        ($t.inputOffer (inputs (sample n)).validIn (inputs (sample n)).data) := by
    have h := (${t}_binding (states (sample n)) (inputs (sample n)).clk (inputs (sample n)).reset
      (inputs (sample n)).validIn (inputs (sample n)).readyOut (inputs (sample n)).data).2.1
    simpa [$t.offeredOut, ${asyncReset ? '$t.visibleSlots, resetFree' : ''}] using h
  have hr := (${t}_binding (states (sample start)) (inputs (sample start)).clk
    (inputs (sample start)).reset (inputs (sample start)).validIn
    (inputs (sample start)).readyOut (inputs (sample start)).data).1
  have accepted : Spec.rvReady ($t.slots (states (sample start)))
      ((inputs (sample start)).readyOut == 1#1) = true := by
    rw [accept] at hr
    simpa ${asyncReset ? '[$t.visibleSlots, resetFree]' : ''} using hr.symm
  obtain ⟨y, hy⟩ : ∃ y, $t.inputOffer 1#1 x = some y := by
    simp [$t.inputOffer, $t.offer]
  obtain ⟨n, hn, deadline, hout, ready⟩ := Spec.${asyncReset ? 'rv_async_event_accepted_deadline' : 'rv_event_accepted_deadline'}
    (depth := $depth) (x := y) (fun t => $t.eventState (states t))
    (fun t => $t.eventInput (inputs t)) sample
    (fun t => by rw [steps]; exact ${t}_event_binding _ _)
    increasing
    (by simpa only [$t.eventState, $t.eventInput, ${t}_bit_low, beq_iff_eq] using active)
    (by simpa only [$t.eventState, $t.eventInput, ${t}_bit_low, beq_iff_eq] using complete)
    (by simpa only [$t.eventInput, ${t}_bit_low] using resetFree)
    (fun _ => by simp [$t.eventState, $t.slots, ${computed ? '$t.rawSlots,' : ''} Spec.rvComplete_length])
    (fun n hn y hx => by
      have h := sink n hn y ((output n).trans hx)
      simpa only [$t.eventInput, beq_iff_eq] using h)
    (by decide) (by simpa [$t.eventInput, valid, payload] using hy) accepted
  exact ⟨n, hn, deadline, (output n).trans (hout.trans hy.symm),
    by simpa only [$t.eventInput, beq_iff_eq] using ready⟩

#kernel_checked Spec.sampled_steps
#kernel_checked Spec.${asyncReset ? 'rv_async_event_accepted_deadline' : 'rv_event_accepted_deadline'}
#kernel_checked ${t}_binding
#kernel_checked ${t}_history
#kernel_checked ${t}_event_binding
#kernel_checked ${t}_event_run
#kernel_checked ${t}_no_edge_hold
#kernel_checked ${t}_edge_reset
#kernel_checked ${t}_event_deadline
''';
}

String _acceptedDeliveryClaim(LeanModel model, int depth,
    {bool bounded = false, bool computed = true}) {
  final t = model.topName;
  final name = '${t}_accepted_${bounded ? 'deadline' : 'delivery'}';
  return '''
theorem $name {w : Nat} (states : Nat → $t.State w)
    (inputs : Nat → $t.In w) (start ${bounded ? 'bound ' : ''}: Nat) (x : BitVec w)
    (steps : ∀ k, states (k + 1) = $t.stepIn (states k) (inputs k))
    (resetFree : ∀ k, (inputs k).reset = 0#1)
    (valid : (inputs start).validIn = 1#1) (payload : (inputs start).data = x)
    (accept : ($t.out (states start) (inputs start).clk (inputs start).reset
      (inputs start).validIn (inputs start).readyOut (inputs start).data).readyIn = 1#1)
    (sink : ∀ k, start ≤ k → ∀ y, $t.offeredOut (states k) (inputs k) = some y →
      Spec.${bounded ? 'Within k bound' : 'EventuallyFrom k'} (fun u => (inputs u).readyOut = 1#1)) :
    ∃ d, start < d ∧ ${bounded ? 'd ≤ start + $depth * (bound + 1) ∧' : ''}
      $t.offeredOut (states d) (inputs d) =
        $t.inputOffer 1#1 x ∧ (inputs d).readyOut = 1#1 := by
  have output (k : Nat) : $t.offeredOut (states k) (inputs k) =
      Spec.rvOutput ($t.slots (states k))
        ($t.inputOffer (inputs k).validIn (inputs k).data) :=
    (${t}_binding (states k) (inputs k).clk (inputs k).reset
      (inputs k).validIn (inputs k).readyOut (inputs k).data).2.1
  have hr : Spec.rvReady ($t.slots (states start)) ((inputs start).readyOut == 1#1) = true := by
    rw [← (${t}_binding (states start) (inputs start).clk (inputs start).reset
      (inputs start).validIn (inputs start).readyOut (inputs start).data).1, accept]
    rfl
  obtain ⟨y, hy⟩ : ∃ y, $t.inputOffer 1#1 x = some y := by
    simp [$t.inputOffer, $t.offer]
  obtain ⟨d, hd, ${bounded ? 'deadline, ' : ''}hout, hr⟩ := Spec.${bounded ? 'rv_accepted_deadline' : 'rv_accepted_progress_responsive'}
    (depth := $depth) (x := y) (fun k => $t.slots (states k))
    (fun k => $t.inputOffer (inputs k).validIn (inputs k).data)
    (fun k => (inputs k).readyOut == 1#1)
    (fun _ => by simp [$t.slots, ${computed ? '$t.rawSlots,' : ''} Spec.rvComplete_length])
    (${t}_evolves states inputs steps resetFree)
    (fun k hk y hx => by
      have h := sink k hk y ((output k).trans hx)
      simpa only [beq_iff_eq] using h)
    (by decide) (by simpa only [valid, payload] using hy) hr
  exact ⟨d, hd, ${bounded ? 'deadline, ' : ''}(output d).trans (hout.trans hy.symm), by simpa using hr⟩
#kernel_checked $name
''';
}

String _computedClaims(LeanModel model, int depth) {
  final t = model.topName;
  final rawDefinitions = [
    ...model.unfoldNames,
    '$t.rawSlots',
    '$t.offer',
    '$t.functions',
    'Spec.rvComputeNext',
    'Spec.rvComputeStep',
    'Spec.rvReady'
  ].join(', ');
  return '''
theorem ${t}_raw_binding {w : Nat} (s : $t.State w)
    (clk reset validIn readyOut : BitVec 1) (data : BitVec w) :
    $t.rawSlots ($t.step s clk reset validIn readyOut data) =
      Spec.rvComputeNext ($t.rawSlots s) ($t.offer validIn data)
        (readyOut == 1#1) (reset == 1#1) $t.functions := by
  cases s
  bv1_cases <;> simp [$rawDefinitions]

/-- Actual output transactions, not a reference-only observation stream. -/
def $t.emitted {w : Nat} : $t.State w → List ($t.In w) → List (BitVec w)
  | _, [] => []
  | s, i :: rest =>
    (if i.readyOut == 1#1 then ($t.offeredOut s i).toList else []) ++
      $t.emitted ($t.stepIn s i) rest

def $t.acceptedResults {w : Nat} : $t.State w → List ($t.In w) → List (BitVec w)
  | _, [] => []
  | s, i :: rest =>
    (if ($t.out s i.clk i.reset i.validIn i.readyOut i.data).readyIn == 1#1
      then ($t.inputOffer i.validIn i.data).toList else []) ++
      $t.acceptedResults ($t.stepIn s i) rest

/-- Emitted results plus pending results equal accepted transformed inputs. -/
theorem ${t}_fifo {w : Nat} (s : $t.State w) (inputs : List ($t.In w))
    (resetFree : ∀ i ∈ inputs, i.reset = 0#1) :
    $t.emitted s inputs ++ Spec.rvContents ($t.slots ($t.runState s inputs)) =
      Spec.rvContents ($t.slots s) ++ $t.acceptedResults s inputs := by
  induction inputs generalizing s with
  | nil => simp [$t.emitted, $t.acceptedResults, $t.runState]
  | cons i rest ih =>
    have hr : i.reset = 0#1 := resetFree i (by simp)
    have htail : ∀ j ∈ rest, j.reset = 0#1 := fun j hj => resetFree j (by simp [hj])
    have h := ${t}_binding s i.clk i.reset i.validIn i.readyOut i.data
    have hnext : $t.slots ($t.stepIn s i) =
        Spec.rvStep ($t.slots s) ($t.inputOffer i.validIn i.data)
          (i.readyOut == 1#1) := by
      simpa [$t.stepIn, $t.cycleIn, $t.step, Spec.rvNext, hr] using h.2.2
    have hc :
        (if i.readyOut == 1#1 then ($t.offeredOut s i).toList else []) ++
          Spec.rvContents ($t.slots ($t.stepIn s i)) =
        Spec.rvContents ($t.slots s) ++
          (if ($t.out s i.clk i.reset i.validIn i.readyOut i.data).readyIn == 1#1
            then ($t.inputOffer i.validIn i.data).toList else []) := by
      simpa only [h.1, $t.offeredOut, h.2.1, hnext] using
        Spec.rvStep_conservation ($t.slots s) ($t.inputOffer i.validIn i.data)
          (i.readyOut == 1#1)
    simp only [$t.emitted, $t.acceptedResults, $t.runState, List.foldl_cons,
      List.append_assoc]
    have ih' := ih ($t.stepIn s i) htail
    simp only [$t.runState] at ih'
    rw [ih', ← List.append_assoc, hc, List.append_assoc]

${_acceptedDeliveryClaim(model, depth)}

${_rawBufferedClaim(model, depth)}
${_rawBufferedClaim(model, depth, bounded: true)}
#kernel_checked ${t}_raw_binding
#kernel_checked ${t}_fifo
''';
}

String _rawBufferedClaim(LeanModel model, int depth, {bool bounded = false}) {
  final t = model.topName;
  final name = '${t}_raw_buffered_${bounded ? 'deadline' : 'waiting'}';
  return '''
theorem $name {w : Nat} (states : Nat → $t.State w)
    (inputs : Nat → $t.In w) (start ${bounded ? 'sourceBound sinkBound ' : ''}: Nat)
    (steps : ∀ k, states (k + 1) = $t.stepIn (states k) (inputs k))
    (resetFree : ∀ k, (inputs k).reset = 0#1)
    (holds : (Spec.rvUpstreamTrace (fun k => $t.rawSlots (states k))
      (fun k => $t.offer (inputs k).validIn (inputs k).data)
      (fun k => (inputs k).readyOut == 1#1)).HoldsOffer)
    (source : (Spec.rvUpstreamTrace (fun k => $t.rawSlots (states k))
      (fun k => $t.offer (inputs k).validIn (inputs k).data)
      (fun k => (inputs k).readyOut == 1#1)).${bounded ? 'SourceWithin' : 'SourceResponds'} .waitForReady start ${bounded ? 'sourceBound' : ''})
    (sink : ∀ k, start ≤ k → ∀ y, $t.offeredOut (states k) (inputs k) = some y →
      Spec.${bounded ? 'Within k sinkBound' : 'EventuallyFrom k'} (fun u => (inputs u).readyOut = 1#1)) :
    ∃ a d x, start ≤ a ∧ ${bounded ? 'a ≤ start + sourceBound + 2 * sinkBound ∧ ' : ''}a < d ∧
      ${bounded ? 'd ≤ start + sourceBound + 2 * sinkBound + $depth * (sinkBound + 1) ∧' : ''}
      $t.offer (inputs a).validIn (inputs a).data = some x ∧
      ($t.out (states a) (inputs a).clk (inputs a).reset (inputs a).validIn
        (inputs a).readyOut (inputs a).data).readyIn = 1#1 ∧
      $t.offeredOut (states d) (inputs d) = $t.inputOffer 1#1 x ∧
      (inputs d).readyOut = 1#1 := by
  have output (k : Nat) : $t.offeredOut (states k) (inputs k) =
      Spec.rvOutput ($t.rawSlots (states k))
        ($t.offer (inputs k).validIn (inputs k).data) := by
    rw [$t.offeredOut, (${t}_binding (states k) (inputs k).clk (inputs k).reset
      (inputs k).validIn (inputs k).readyOut (inputs k).data).2.1]
    have mapped : $t.inputOffer (inputs k).validIn (inputs k).data =
        ($t.offer (inputs k).validIn (inputs k).data).map
          (Spec.pipelineCompose $t.functions $depth) := by
      by_cases hv : (inputs k).validIn = 1#1 <;> simp [$t.inputOffer, $t.offer, hv]
    rw [mapped]
    exact Spec.rvComplete_output ($t.rawSlots (states k)) $t.functions _
  have hstep (k : Nat) : $t.rawSlots (states (k + 1)) =
      Spec.rvComputeStep ($t.rawSlots (states k))
        ($t.offer (inputs k).validIn (inputs k).data)
        ((inputs k).readyOut == 1#1) $t.functions := by
    rw [steps]
    have h := ${t}_raw_binding (states k) (inputs k).clk (inputs k).reset
      (inputs k).validIn (inputs k).readyOut (inputs k).data
    simpa [$t.stepIn, $t.cycleIn, $t.step, Spec.rvComputeNext, resetFree] using h
  obtain ⟨a, d, x, ha, ${bounded ? 'adeadline, ' : ''}had, ${bounded ? 'ddeadline, ' : ''}hx, hr, hout, hd⟩ := Spec.${bounded ? 'rvCompute_buffered_deadline' : 'rvCompute_buffered_waiting_progress'}
    (fun k => $t.rawSlots (states k))
    (fun k => $t.offer (inputs k).validIn (inputs k).data)
    (fun k => (inputs k).readyOut == 1#1) $t.functions
    (depth := $depth) (fun _ => rfl) (by decide) hstep holds source
    (fun k hk y hx => by
      have h := sink k hk y ((output k).trans hx)
      simpa only [beq_iff_eq] using h)
  refine ⟨a, d, x, ha, ${bounded ? 'adeadline, ' : ''}had, ${bounded ? 'ddeadline, ' : ''}hx, ?_, ?_, by simpa using hd⟩
  · have h := (${t}_binding (states a) (inputs a).clk (inputs a).reset
      (inputs a).validIn (inputs a).readyOut (inputs a).data).1
    simp only [$t.slots, Spec.rvComplete_ready] at h
    rw [← h] at hr
    simpa using hr
  · simpa [$t.inputOffer, $t.offer] using (output d).trans hout
#kernel_checked $name
''';
}

Future<String> _eventReplay(LeanModel model, List<Vector> vectors) async {
  final inputValues = <String, dynamic>{};
  for (final vector in vectors) {
    inputValues.addAll(vector.inputValues);
    model.addVector({
      for (final entry in model.top.inputs.entries)
        entry.key:
            LogicValue.of(inputValues[entry.key], width: entry.value.width)
    }, {
      for (final entry in model.top.outputs.entries)
        entry.key: vector.expectedOutputValues.containsKey(entry.key)
            ? LogicValue.of(vector.expectedOutputValues[entry.key],
                width: entry.value.width)
            : LogicValue.filled(entry.value.width, LogicValue.x)
    });
  }
  await SimCompare.checkFunctionalVector(model.top, vectors);
  expectSystemVerilogAgrees(model);
  return model.vectorGuards();
}

Future<LeanModel> _splitElasticModel(int width) =>
    leanDutModel('SplitElasticClocks', {
      'clk0': 1,
      'clk1': 1,
      'reset': 1,
      'validIn': 1,
      'readyOut': 1,
      'data': width
    }, (i) {
      final ready = Logic(name: 'bridgeReady');
      final first = ReadyValidPipeline(i['clk0']!, i['validIn']!, ready,
          stages: [(_) => []],
          signals: [i['data']!],
          reset: i['reset'],
          asyncReset: true);
      final held = first.get(i['data']!);
      final second = ReadyValidPipeline(
          i['clk1']!, first.validPipeOut, i['readyOut']!,
          stages: [(_) => []],
          signals: [held],
          reset: i['reset'],
          asyncReset: true);
      ready <= second.readyPipeIn;
      return {
        'upValid': first.validPipeOut,
        'upData': held,
        'validOut': second.validPipeOut,
        'dataOut': second.get(held),
        'readyIn': first.readyPipeIn
      };
    }, synthesizer: LeanSynthesizer(eventDriven: true, genericWidths: true));

String _splitElasticProofs(LeanModel model) {
  final t = model.topName;
  final elements = model.topDefinition.result.modelStateElements;
  List<String> fields(String prefix) {
    final candidates = elements.entries.where(
        (e) => e.value is Logic && (e.value as Logic).name.startsWith(prefix));
    final first = candidates
        .singleWhere((e) => (e.value as Logic).name == '${prefix}_stage1_i');
    return [first.key, candidates.singleWhere((e) => e.key != first.key).key];
  }

  final valid = fields('validIn');
  final data = fields('data');
  final u =
      [...model.unfoldNames, '$t.stepIn', '$t.cycleIn', '$t.step'].join(', ');
  return '''
def $t.slots {w : Nat} (s : $t.State w) : List (Option (BitVec w)) :=
  [if s.${valid[0]} = 1#1 then some s.${data[0]} else none,
   if s.${valid[1]} = 1#1 then some s.${data[1]} else none]
def $t.offer {w : Nat} (i : $t.In w) : Option (BitVec w) :=
  if i.validIn = 1#1 then some i.data else none
def $t.fires {w : Nat} (s : $t.State w) (i : $t.In w) (stage : Nat) : Bool :=
  if stage = 0 then (s.previous_clk0 == 0#1) && (i.clk0 == 1#1)
  else (s.previous_clk1 == 0#1) && (i.clk1 == 1#1)

theorem ${t}_binding {w : Nat} (s : $t.State w) (i : $t.In w) (resetFree : i.reset = 0#1) :
    $t.slots ($t.stepIn s i) =
      Spec.rvClockedStep ($t.slots s) ($t.offer i) (i.readyOut == 1#1) ($t.fires s i) := by
  cases s
  cases i
  bv1_cases <;> simp_all [$u, $t.slots, $t.offer, $t.fires, Spec.rvClockedStep, Spec.rvReady]

theorem ${t}_loss {w : Nat} (s : $t.State w) (i : $t.In w) (x : BitVec w)
    (occupied : $t.slots s = [some x, none])
    (history0 : s.previous_clk0 = 0#1) (history1 : s.previous_clk1 = 0#1)
    (c0 : i.clk0 = 1#1) (c1 : i.clk1 = 0#1)
    (reset : i.reset = 0#1) (valid : i.validIn = 0#1) (ready : i.readyOut = 0#1) :
    $t.slots ($t.stepIn s i) = [none, none] := by
  simpa [$t.offer, $t.fires, occupied, history0, history1, c0, c1, valid, ready,
    Spec.rvClockedStep, Spec.rvReady] using ${t}_binding s i reset

theorem ${t}_duplication {w : Nat} (s : $t.State w) (i : $t.In w) (x : BitVec w)
    (occupied : $t.slots s = [some x, none])
    (history0 : s.previous_clk0 = 0#1) (history1 : s.previous_clk1 = 0#1)
    (c0 : i.clk0 = 0#1) (c1 : i.clk1 = 1#1)
    (reset : i.reset = 0#1) (valid : i.validIn = 0#1) (ready : i.readyOut = 0#1) :
    $t.slots ($t.stepIn s i) = [some x, some x] := by
  simpa [$t.offer, $t.fires, occupied, history0, history1, c0, c1, valid, ready,
    Spec.rvClockedStep, Spec.rvReady] using ${t}_binding s i reset
#kernel_checked Spec.rvClockedStep_lockstep
#kernel_checked Spec.rvClockedStep_loses
#kernel_checked Spec.rvClockedStep_duplicates
#kernel_checked ${t}_binding
#kernel_checked ${t}_loss
#kernel_checked ${t}_duplication
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Held-high clocks, falling edges, and reset pulses away from sampling
  // edges must not advance or flush synchronous ready/valid transactions.
  test(
      'event pipelines bind edge-count deadlines and ignore nonsampling events',
      () async {
    final checks = LeanChecks();
    for (final computed in [false, true]) {
      for (final depth in [1, 3]) {
        final hashes = <String>{};
        for (final width in [2, 8, 65]) {
          final model =
              await _model(depth, width, computed: computed, eventDriven: true);
          hashes.add(model.topDefinition.contentHash);
          if (width == 2) {
            checks.add(model,
                _binding(model, depth, computed: computed, eventDriven: true),
                imports: const ['Rohd.Spec.ReadyValid']);
          }
          if (width == 8) {
            final result = _expectedResult(5, depth, computed: computed);
            Map<String, int> expected(int stage, {bool ready = true}) => {
                  'validOut': stage == depth - 1 ? 1 : 0,
                  'readyIn': !ready && depth == 1 && stage == 0 ? 0 : 1,
                  if (stage == depth - 1) 'dataOut': result
                };
            final vectors = [
              Vector({
                'clk': 0,
                'reset': 1,
                'validIn': 0,
                'readyOut': 1,
                'data': 0
              }, {}),
              Vector({'clk': 1}, {'validOut': 0, 'readyIn': 1}),
              for (var edge = 0; edge <= depth; edge++) ...[
                Vector({
                  'clk': 0,
                  'reset': 0,
                  'validIn': edge == 0 ? 1 : 0,
                  'readyOut': 1,
                  'data': edge == 0 ? 5 : 0
                }, expected(edge - 1)),
                Vector({'clk': 1}, expected(edge)),
                for (var extra = 0; extra <= edge; extra++) ...[
                  Vector({
                    'clk': 1,
                    'reset': 1,
                    'validIn': 1,
                    'readyOut': 0,
                    'data': 9 + extra
                  }, expected(edge, ready: false)),
                  Vector({'reset': 0, 'readyOut': 1, 'data': 17 + extra},
                      expected(edge))
                ]
              ],
              Vector({
                'clk': 0,
                'reset': 0,
                'validIn': 1,
                'readyOut': 1,
                'data': 5
              }, {
                'validOut': 0,
                'readyIn': 1
              }),
              Vector({'clk': 1}, expected(0)),
              Vector({'clk': 0, 'reset': 1, 'readyOut': 0},
                  expected(0, ready: false)),
              Vector({'clk': 1}, {'validOut': 0, 'readyIn': 1}),
              Vector({'clk': 0, 'reset': 0, 'validIn': 0, 'readyOut': 1},
                  {'validOut': 0, 'readyIn': 1})
            ];
            checks.add(model, await _eventReplay(model, vectors),
                suffix: 'EventReplay');
          }
          await Simulator.reset();
        }
        expect(hashes, hasLength(1),
            reason: 'Event bindings must remain payload-width independent.');
      }
    }
    await checks.run();
  });

  // Assert reset while holding the clock high and presenting a pending offer.
  // Release must not capture it; a fresh reset-free episode can deliver again.
  test(
      'async elastic reset cancels transactions '
      'and permits edge-count recovery', () async {
    final checks = LeanChecks();
    for (final computed in [false, true]) {
      for (final depth in [1, 3]) {
        final hashes = <String>{};
        for (final width in [2, 8, 65]) {
          final model = await _model(depth, width,
              computed: computed, eventDriven: true, asyncReset: true);
          hashes.add(model.topDefinition.contentHash);
          if (width == 2) {
            checks.add(
                model,
                _binding(model, depth,
                    computed: computed, eventDriven: true, asyncReset: true),
                imports: const ['Rohd.Spec.ReadyValid']);
          }
          if (width == 8) {
            final result = _expectedResult(5, depth, computed: computed);
            final recovered = _expectedResult(7, depth, computed: computed);
            Map<String, int> expected(int edge, {bool recovery = false}) => {
                  'validOut': edge == depth - 1 ? 1 : 0,
                  'readyIn': 1,
                  if (edge == depth - 1)
                    'dataOut': recovery ? recovered : result
                };
            final vectors = [
              Vector({
                'clk': 0,
                'reset': 0,
                'validIn': 0,
                'readyOut': 1,
                'data': 0
              }, {}),
              Vector({'reset': 1}, {'validOut': 0, 'readyIn': 1}),
              Vector({'reset': 0}, {'validOut': 0, 'readyIn': 1}),
              for (var edge = 0; edge < depth; edge++) ...[
                Vector({
                  'clk': 0,
                  'validIn': edge == 0 ? 1 : 0,
                  'data': edge == 0 ? 5 : 0
                }, expected(edge - 1)),
                Vector({'clk': 1}, expected(edge))
              ],
              Vector({'reset': 1, 'readyOut': 0, 'validIn': 1, 'data': 9},
                  {'validOut': 0, 'readyIn': 1}),
              Vector({'reset': 0}, {'validOut': 0, 'readyIn': 1}),
              Vector({'data': 17}, {'validOut': 0, 'readyIn': 1}),
              for (var edge = 0; edge <= depth; edge++) ...[
                Vector({
                  'clk': 0,
                  'readyOut': 1,
                  'validIn': edge == 0 ? 1 : 0,
                  'data': edge == 0 ? 7 : 0
                }, expected(edge - 1, recovery: true)),
                Vector({'clk': 1}, expected(edge, recovery: true))
              ]
            ];
            checks.add(model, await _eventReplay(model, vectors),
                suffix: 'AsyncCancellationRecovery');
          }
          await Simulator.reset();
        }
        expect(hashes, hasLength(1));
      }
    }
    await checks.run();
  });

  // Ignoring assertion between clock edges must fail the behavioral binding.
  test('async elastic pipelines reject synchronous-only reset assumptions',
      () async {
    final model = await _model(1, 8, eventDriven: true, asyncReset: true);
    final result = await (LeanChecks()
          ..add(model, _binding(model, 1, eventDriven: true),
              imports: const ['Rohd.Spec.ReadyValid']))
        .build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('unsolved goals'));
    expect(result.output, isNot(contains('Unknown identifier')));
  });

  // A per-cycle transition is false when an event does not raise the clock.
  test('event pipelines reject an unconditional per-cycle binding', () async {
    final model = await _model(1, 8, eventDriven: true);
    final result = await (LeanChecks()
          ..add(model, _binding(model, 1),
              imports: const ['Rohd.Spec.ReadyValid']))
        .build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('unsolved goals'));
  });

  // Synchronous elastic equations need a shared sampling event. Splitting
  // the clocks can lose or duplicate even in an ideal two-state simulation.
  test('split elastic clocks have checked loss and duplication counterexamples',
      () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final width in [2, 8, 65]) {
      final model = await _splitElasticModel(width);
      hashes.add(model.topDefinition.contentHash);
      if (width == 2) {
        checks.add(model, _splitElasticProofs(model),
            imports: const ['Rohd.Spec.ReadyValid']);
      }
      if (width == 8) {
        checks.add(
            model,
            await _eventReplay(model, [
              Vector({
                'clk0': 0,
                'clk1': 0,
                'reset': 0,
                'validIn': 0,
                'readyOut': 0,
                'data': 5
              }, {}),
              Vector({'reset': 1}, {'upValid': 0, 'validOut': 0}),
              Vector({'reset': 0, 'validIn': 1}, {'upValid': 0, 'validOut': 0}),
              Vector({'clk0': 1}, {'upValid': 1, 'upData': 5, 'validOut': 0}),
              Vector({'clk0': 0, 'validIn': 0}, {'upValid': 1, 'validOut': 0}),
              Vector({'clk0': 1}, {'upValid': 0, 'validOut': 0}),
              Vector({'reset': 1, 'clk0': 0}, {'upValid': 0, 'validOut': 0}),
              Vector({'reset': 0, 'validIn': 1}, {'upValid': 0, 'validOut': 0}),
              Vector({'clk0': 1}, {'upValid': 1, 'upData': 5, 'validOut': 0}),
              Vector({'clk0': 0, 'validIn': 0}, {'upValid': 1, 'validOut': 0}),
              Vector({'clk1': 1},
                  {'upValid': 1, 'upData': 5, 'validOut': 1, 'dataOut': 5}),
              Vector({'clk1': 0, 'readyOut': 1},
                  {'upValid': 1, 'validOut': 1, 'dataOut': 5}),
              Vector({'clk1': 1}, {'upValid': 1, 'validOut': 1, 'dataOut': 5}),
            ]),
            suffix: 'SplitClockCounterexamples');
      }
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  // Payload widths remain symbolic; each distinct generated depth has its
  // own structural binding, and the specification's depth is unbounded.
  test('elastic pipelines refine FIFO safety and fair transaction delivery',
      () async {
    final checks = LeanChecks();
    for (final depth in [1, 3]) {
      final hashes = <String>{};
      for (final width in [1, 8, 65]) {
        final clock = SimpleClockGenerator(10).clk;
        final model = await _model(depth, width, clock: clock);
        hashes.add(model.topDefinition.contentHash);
        if (width == 1) {
          checks.add(model, _binding(model, depth),
              imports: const ['Rohd.Spec.ReadyValid']);
        }
        if (width == 8) {
          checks.add(model, await leanRandomCosim(model, clock),
              suffix: 'Cosim');
          expectSystemVerilogAgrees(model, clk: clock);
        }
        await Simulator.reset();
      }
      expect(hashes, hasLength(1));
    }
    await checks.run();
  });

  // Addition, inversion and multiplication do not commute. Their order and
  // stall behavior must be proved, not inferred from a successful transfer.
  test('computed elastic pipelines refine ordered results and delivery',
      () async {
    final checks = LeanChecks();
    for (final depth in [1, 3]) {
      final hashes = <String>{};
      // A one-bit ROHD literal 3 elaborates as 1, producing a different
      // constant binding. These seeds retain the intended literal.
      for (final width in [2, 8, 65]) {
        final clock = SimpleClockGenerator(10).clk;
        final model = await _model(depth, width, clock: clock, computed: true);
        hashes.add(model.topDefinition.contentHash);
        if (width == 2) {
          checks.add(model, _binding(model, depth, computed: true),
              imports: const ['Rohd.Spec.ReadyValid']);
        }
        if (width == 8) {
          checks.add(model, await leanRandomCosim(model, clock),
              suffix: 'Cosim');
          expectSystemVerilogAgrees(model, clk: clock);
        }
        await Simulator.reset();
      }
      expect(hashes, hasLength(1));
    }
    await checks.run();
  });

  // An apparently plausible stage contract must not silently reorder work.
  test('computed elastic bindings reject a wrong stage order', () async {
    final model = await _model(3, 8, computed: true);
    final result = await (LeanChecks()
          ..add(model, _binding(model, 3, computed: true, wrongOrder: true),
              imports: const ['Rohd.Spec.ReadyValid']))
        .build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('unsolved goals'),
        reason: 'Wrong computation order must fail the behavioral binding.');
    expect(result.output, isNot(contains('type mismatch')));
  });

  // Assertion order is distinct from permission to wait. Both waiting
  // endpoints can satisfy their local response rules and still deadlock.
  test('handshake ordering and waiting policies have explicit contracts',
      () async {
    final model = await _model(0, 8);
    final t = model.topName;
    final checks = LeanChecks()..add(model, '''
theorem ${t}_bypass {w : Nat} (clk reset valid ready : BitVec 1) (data : BitVec w) :
    ($t clk reset valid ready data).readyIn = ready ∧
    ($t clk reset valid ready data).validOut = valid ∧
    ($t clk reset valid ready data).dataOut = data :=
  ⟨rfl, rfl, rfl⟩

def ordered (firstValid firstReady : Nat) : Spec.RVTrace Unit :=
  ⟨fun t => decide (firstValid ≤ t), fun t => decide (firstReady ≤ t),
    fun _ => false, fun _ => ()⟩

theorem ready_then_valid :
    (ordered 1 0).SourceResponds .waitForReady 0 ∧
    (ordered 1 0).SinkResponds .independent 0 ∧
    ¬(ordered 1 0).Transfer 0 ∧ (ordered 1 0).Transfer 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _ _ _
    exact ⟨max t 1, by omega,
      by simpa only [ordered, decide_eq_true_eq] using Nat.le_max_right t 1⟩
  · intro t _ _
    exact ⟨t, by omega, by simp [ordered]⟩
  · simp [ordered, Spec.RVTrace.Transfer]
  · simp [ordered, Spec.RVTrace.Transfer]

theorem valid_then_ready :
    (ordered 0 1).SourceResponds .independent 0 ∧
    (ordered 0 1).SinkResponds .waitForValid 0 ∧
    ¬(ordered 0 1).Transfer 0 ∧ (ordered 0 1).Transfer 1 := by
  refine ⟨⟨0, by omega, by simp [ordered]⟩, ?_, ?_, ?_⟩
  · intro t _ _ _
    exact ⟨max t 1, by omega,
      by simpa only [ordered, decide_eq_true_eq] using Nat.le_max_right t 1⟩
  · simp [ordered, Spec.RVTrace.Transfer]
  · simp [ordered, Spec.RVTrace.Transfer]

theorem simultaneous : (ordered 0 0).Transfer 0 := by
  simp [ordered, Spec.RVTrace.Transfer]

theorem waiting_pair_is_not_compatible :
    ¬Spec.RVCompatible .waitForReady .waitForValid := by
  simp [Spec.RVCompatible]

theorem ordering_holds (v r : Nat) : (ordered v r).HoldsOffer := by
  intro t _ _ hv _
  constructor
  · have hv' : v ≤ t := of_decide_eq_true hv
    change decide (v ≤ t + 1) = true
    simp only [decide_eq_true_eq]
    omega
  · rfl

def pulsed : Spec.RVTrace Unit :=
  ⟨fun t => decide (t % 2 = 0), fun t => decide (t % 2 = 1),
    fun _ => false, fun _ => ()⟩

theorem recurring_signals_are_not_enough :
    Spec.RecursFrom 0 (fun t => pulsed.valid t = true) ∧
    Spec.RecursFrom 0 (fun t => pulsed.ready t = true) ∧
    ¬Spec.EventuallyFrom 0 pulsed.Transfer ∧ ¬pulsed.HoldsOffer := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _
    exact ⟨2 * t, by omega, by simp [pulsed]⟩
  · intro t _
    exact ⟨2 * t + 1, by omega, by simp [pulsed, Nat.add_mod]⟩
  · rintro ⟨t, _, _, hv, hr⟩
    have hv' : t % 2 = 0 := of_decide_eq_true hv
    have hr' : t % 2 = 1 := of_decide_eq_true hr
    omega
  · intro holds
    have hv := (holds 0 rfl rfl (by decide) (by decide)).1
    simpa [pulsed] using hv

def finiteEpisode : Spec.RVTrace Unit :=
  ⟨fun t => decide (t = 1), fun t => decide (t ≤ 1),
    fun _ => false, fun _ => ()⟩

theorem completed_episode_needs_no_more_ready :
    finiteEpisode.SourceResponds .waitForReady 0 ∧
    finiteEpisode.SinkResponds .independent 0 ∧
    finiteEpisode.Transfer 1 ∧
    (∀ t, 1 < t → finiteEpisode.ready t = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _ _ hr
    have ht : t ≤ 1 := of_decide_eq_true hr
    exact ⟨1, ht, by decide⟩
  · intro t _ pending
    by_cases ht : t ≤ 1
    · exact ⟨1, ht, by decide⟩
    · exact False.elim (pending 1 (by omega) (by omega)
        (by simp [finiteEpisode, Spec.RVTrace.Transfer]))
  · simp [finiteEpisode, Spec.RVTrace.Transfer]
  · intro t ht
    simp [finiteEpisode, show ¬t ≤ 1 by omega]

theorem bounded_completed_episode_needs_no_more_ready :
    finiteEpisode.SourceWithin .waitForReady 0 1 ∧
    finiteEpisode.SinkWithin .independent 0 0 ∧
    Spec.Within 0 1 finiteEpisode.Transfer := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _ _ hr
    have ht : t ≤ 1 := of_decide_eq_true hr
    exact ⟨1, ht, by omega, by decide⟩
  · intro t _ pending
    by_cases ht : t ≤ 1
    · exact ⟨t, by omega, by omega, by simp [finiteEpisode, ht]⟩
    · exact False.elim (pending 1 (by omega) (by omega)
        (by simp [finiteEpisode, Spec.RVTrace.Transfer]))
  · exact ⟨1, by omega, by omega,
      by simp [finiteEpisode, Spec.RVTrace.Transfer]⟩
#kernel_checked ready_then_valid
#kernel_checked ${t}_bypass
#kernel_checked valid_then_ready
#kernel_checked simultaneous
#kernel_checked ordering_holds
#kernel_checked recurring_signals_are_not_enough
#kernel_checked completed_episode_needs_no_more_ready
#kernel_checked bounded_completed_episode_needs_no_more_ready
#kernel_checked waiting_pair_is_not_compatible
#kernel_checked Spec.rv_circular_wait_deadlock
''', imports: const ['Rohd.Spec.ReadyValid']);
    await checks.run();
  });

  // Endpoints choose their own launch policy. In particular, both may wait
  // across a nonempty buffer; the sink responds only to visible output valid.
  test('buffered waiting endpoints deliver ordered data under backpressure',
      () async {
    final checks = LeanChecks();
    for (final computed in [false, true]) {
      for (final depth in [1, 3]) {
        for (final waitForReady in [false, true]) {
          for (final waitForValid in [false, true]) {
            final clock = SimpleClockGenerator(10).clk;
            final model =
                await _model(depth, 8, clock: clock, computed: computed);
            final queued = <int>[];
            var accepted = 0;
            var delivered = 0;
            var offering = false;
            const count = 5;
            final proof = await leanCosimTrace(model, clock, (cycle) {
              if (cycle > 0) {
                final previous = model.vectors.last;
                if (previous.inputs['reset']!.toInt() == 0) {
                  if (previous.inputs['validIn']!.toInt() == 1 &&
                      previous.outputs['readyIn']!.toInt() == 1) {
                    queued.add(_expectedResult(
                        previous.inputs['data']!.toInt(), depth,
                        computed: computed));
                    accepted++;
                    offering = false;
                  }
                  if (previous.outputs['validOut']!.toInt() == 1 &&
                      previous.inputs['readyOut']!.toInt() == 1) {
                    expect(queued, isNotEmpty,
                        reason: 'Output cannot precede acceptance.');
                    expect(previous.outputs['dataOut']!.toInt(),
                        queued.removeAt(0),
                        reason: 'Accepted payloads must retain FIFO order.');
                    delivered++;
                  }
                }
              }
              final resetting = cycle < 2;
              if (!resetting &&
                  accepted < count &&
                  (!waitForReady ||
                      model.top.output('readyIn').value.toInt() == 1)) {
                offering = true;
              }
              final visibleValid =
                  model.top.output('validOut').value == LogicValue.one;
              model
                ..driveInput('reset', LogicValue.ofInt(resetting ? 1 : 0, 1))
                ..driveInput('validIn', LogicValue.ofInt(offering ? 1 : 0, 1))
                ..driveInput(
                    'readyOut',
                    LogicValue.ofInt(
                        !resetting &&
                                cycle % 3 == 0 &&
                                (!waitForValid || visibleValid)
                            ? 1
                            : 0,
                        1))
                ..driveInput('data', LogicValue.ofInt(accepted + 1, 8));
            });
            expect(accepted, count,
                reason: 'The producer must not remain waiting for ready.');
            expect(delivered, count,
                reason: 'Responsive consumers must drain the pipeline.');
            expect(queued, isEmpty);
            checks.add(model, proof,
                suffix:
                    'Policies${waitForReady ? 1 : 0}${waitForValid ? 1 : 0}');
            expectSystemVerilogAgrees(model, clk: clock);
            await Simulator.reset();
          }
        }
      }
    }
    await checks.run();
  });

  // Consumers use the latest allowed response, not permanently-high ready.
  // Check actual acceptance/emission times and the bound's zero-delay edge.
  test('bounded endpoint responses meet measured pipeline delivery deadlines',
      () async {
    final checks = LeanChecks();
    const values = [255, 127, 0, 1, 87];
    for (final computed in [false, true]) {
      for (final depth in [1, 3]) {
        for (final bound in [0, 2]) {
          final sourceBound = bound;
          final clock = SimpleClockGenerator(10).clk;
          final model =
              await _model(depth, 8, clock: clock, computed: computed);
          final queued = <({int data, int acceptedAt, int episodeStart})>[];
          var accepted = 0;
          var delivered = 0;
          var episodeStart = 2;
          int? readySeen;
          int? outputSeen;
          var offering = false;
          final proof = await leanCosimTrace(model, clock, (cycle) {
            if (cycle > 0) {
              final previous = model.vectors.last;
              if (previous.inputs['reset']!.toInt() == 0) {
                if (previous.inputs['validIn']!.toInt() == 1 &&
                    previous.outputs['readyIn']!.toInt() == 1) {
                  expect(cycle - 1,
                      lessThanOrEqualTo(episodeStart + sourceBound + 2 * bound),
                      reason: 'Bounded source launch must reach acceptance.');
                  queued.add((
                    data: _expectedResult(
                        previous.inputs['data']!.toInt(), depth,
                        computed: computed),
                    acceptedAt: cycle - 1,
                    episodeStart: episodeStart
                  ));
                  accepted++;
                  offering = false;
                  readySeen = null;
                  episodeStart = cycle;
                }
                if (previous.outputs['validOut']!.toInt() == 1 &&
                    previous.inputs['readyOut']!.toInt() == 1) {
                  expect(queued, isNotEmpty);
                  final item = queued.removeAt(0);
                  final delay = cycle - 1 - item.acceptedAt;
                  expect(previous.outputs['dataOut']!.toInt(), item.data);
                  expect(delay, greaterThan(0));
                  expect(delay, lessThanOrEqualTo(depth * (bound + 1)),
                      reason:
                          'Depth and bounded backpressure determine delivery.');
                  expect(
                      cycle - 1,
                      lessThanOrEqualTo(item.episodeStart +
                          sourceBound +
                          2 * bound +
                          depth * (bound + 1)));
                  if (bound == 0 || (depth == 1 && delivered == 0)) {
                    expect(delay, depth * (bound + 1),
                        reason:
                            'Exercise the exact inclusive deadline boundary.');
                  }
                  delivered++;
                  outputSeen = null;
                }
              }
            }
            final resetting = cycle < 2;
            if (!resetting &&
                model.top.output('validOut').value == LogicValue.one) {
              outputSeen ??= cycle;
            }
            final ready = outputSeen != null && cycle >= outputSeen! + bound;
            model.driveInput('readyOut', LogicValue.ofInt(ready ? 1 : 0, 1));
            if (!resetting &&
                accepted < values.length &&
                model.top.output('readyIn').value == LogicValue.one) {
              readySeen ??= cycle;
            }
            if (!resetting &&
                readySeen != null &&
                cycle >= readySeen! + sourceBound &&
                accepted < values.length) {
              offering = true;
            }
            model
              ..driveInput('reset', LogicValue.ofInt(resetting ? 1 : 0, 1))
              ..driveInput('validIn', LogicValue.ofInt(offering ? 1 : 0, 1))
              ..driveInput(
                  'data',
                  LogicValue.ofInt(
                      accepted < values.length ? values[accepted] : 0, 8));
          }, cycles: 60);
          expect(accepted, values.length);
          expect(delivered, values.length);
          expect(queued, isEmpty);
          final vectors = model.vectors.toList();
          for (final (time, vector) in vectors.indexed) {
            if (vector.inputs['reset']!.toInt() == 0 &&
                vector.outputs['validOut'] == LogicValue.one) {
              expect(
                  vectors
                      .skip(time)
                      .take(bound + 1)
                      .any((v) => v.inputs['readyOut'] == LogicValue.one),
                  isTrue,
                  reason: 'The trace must satisfy the sink-response premise.');
            }
          }
          checks.add(model, proof, suffix: 'Deadline$bound');
          expectSystemVerilogAgrees(model, clk: clock);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // A ReadyValidPipeline is a utility; this extra parent verifies that all
  // data and backward-ready wiring also crosses a real child boundary.
  test('elastic pipeline wiring survives nested module composition', () async {
    final clock = SimpleClockGenerator(10).clk;
    final model = await leanDutModel('NestedElasticPipeline',
        {'clk': 1, 'reset': 1, 'validIn': 1, 'readyOut': 1, 'data': 8}, (i) {
      final child = LeanTestDut(
          'ElasticChild', i, (i) => _pipeline(i, 3, computed: true));
      return {
        for (final port in ['dataOut', 'validOut', 'readyIn'])
          port: child.output(port)
      };
    },
        signals: {'clk': clock},
        synthesizer: LeanSynthesizer(genericWidths: true));
    await (LeanChecks()
          ..add(model, await leanRandomCosim(model, clock), suffix: 'Cosim'))
        .run();
    expectSystemVerilogAgrees(model, clk: clock);
  });
}
