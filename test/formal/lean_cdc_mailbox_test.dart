// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_cdc_mailbox_test.dart
// Toggle mailbox ownership, coordinated reset, and independent clock events.
//
// 2026 December 2
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/simcompare.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

class _Mailbox extends Module {
  _Mailbox(Logic sourceClk, Logic sinkClk, Logic reset, Logic validIn,
      Logic readyOut, Logic data,
      {bool badReset = false})
      : super(definitionName: 'ToggleMailbox') {
    sourceClk = addInput('sourceClk', sourceClk);
    sinkClk = addInput('sinkClk', sinkClk);
    reset = addInput('reset', reset);
    validIn = addInput('validIn', validIn);
    readyOut = addInput('readyOut', readyOut);
    data = addInput('data', data, width: data.width);
    final request = addOutput('request');
    final acknowledge = addOutput('acknowledge');
    final request1 = addOutput('request1');
    final request2 = addOutput('request2');
    final acknowledge1 = addOutput('acknowledge1');
    final acknowledge2 = addOutput('acknowledge2');
    final payload = addOutput('payload', width: data.width);
    final readyIn = addOutput('readyIn');
    final validOut = addOutput('validOut');
    readyIn <= ~reset & request.eq(acknowledge2);
    validOut <= ~reset & request2.neq(acknowledge);
    request <=
        flop(sourceClk, ~request,
            en: validIn & readyIn, reset: reset, asyncReset: true);
    payload <=
        flop(sourceClk, data,
            en: validIn & readyIn, reset: reset, asyncReset: true);
    acknowledge <=
        flop(sinkClk, request2,
            en: readyOut & validOut, reset: reset, asyncReset: true);
    request1 <= flop(sinkClk, request, reset: reset, asyncReset: true);
    request2 <= flop(sinkClk, request1, reset: reset, asyncReset: true);
    acknowledge1 <=
        flop(sourceClk, acknowledge, reset: reset, asyncReset: true);
    acknowledge2 <=
        flop(sourceClk, acknowledge1, reset: reset, asyncReset: !badReset);
    addOutput('dataOut', width: data.width) <= payload;
  }
}

Future<LeanModel> _model(int width, {bool badReset = false}) => leanModelOf(
    _Mailbox(Logic(), Logic(), Logic(), Logic(), Logic(), Logic(width: width),
        badReset: badReset),
    synthesizer: LeanSynthesizer(eventDriven: true, genericWidths: true));

String _proofs(LeanModel model) {
  final t = model.topName;
  final elements = model.topDefinition.result.modelStateElements;
  String field(String name) => elements.entries
      .singleWhere(
          (e) => identical(e.value, model.top.output(name).srcConnection))
      .key;
  const controls = [
    'request',
    'acknowledge',
    'request1',
    'request2',
    'acknowledge1',
    'acknowledge2'
  ];
  final payload = field('payload');
  final u = [
    ...model.unfoldNames,
    '$t.stepIn',
    '$t.cycleIn',
    '$t.step',
    '$t.view',
    '$t.input',
    'Spec.cdcNext',
    'Spec.cdcControlNext',
    'Spec.cdcAccept',
    'Spec.cdcEmit',
    'Spec.cdcReady',
    'Spec.cdcValid'
  ].join(', ');
  final dependencies = {
    'request': [
      's.${field('request')}',
      's.${field('acknowledge2')}',
      's.previous_sourceClk',
      'i.sourceClk',
      'i.validIn'
    ],
    'acknowledge': [
      's.${field('acknowledge')}',
      's.${field('request2')}',
      's.previous_sinkClk',
      'i.sinkClk',
      'i.readyOut'
    ],
    'request1': ['s.${field('request')}', 's.previous_sinkClk', 'i.sinkClk'],
    'request2': ['s.${field('request1')}', 's.previous_sinkClk', 'i.sinkClk'],
    'acknowledge1': [
      's.${field('acknowledge')}',
      's.previous_sourceClk',
      'i.sourceClk'
    ],
    'acknowledge2': [
      's.${field('acknowledge1')}',
      's.previous_sourceClk',
      'i.sourceClk'
    ],
    'payload': [
      's.${field('request')}',
      's.${field('acknowledge2')}',
      's.previous_sourceClk',
      'i.sourceClk',
      'i.validIn'
    ]
  };
  String component(String name) {
    final projection = name == 'payload' ? 'payload' : 'control.$name';
    final ds = dependencies[name]!;
    return '''
  have h_$name : ($t.view ($t.stepIn s i)).$projection =
      (Spec.cdcNext ($t.view s) ($t.input s i) 0#w).$projection := by
    ${[
      for (var j = 0; j < ds.length; j++) 'generalize h$j : ${ds[j]} = b$j'
    ].join('\n    ')}
    bv1_cases <;> simp_all [$u]
''';
  }

  final resetFields = controls
      .map((name) => 'have b_$name : s.${field(name)} = 0#1 :=\n        '
          '(${t}_bit_low _).mp (congrArg (fun x => x.control.$name) clear)')
      .join('\n      ');
  return '''
def $t.view {w : Nat} (s : $t.State w) : Spec.CDCState (BitVec w) :=
  ⟨⟨${[
    for (final name in controls) 's.${field(name)} == 1#1'
  ].join(', ')}⟩, s.$payload⟩
def $t.input {w : Nat} (s : $t.State w) (i : $t.In w) : Spec.CDCInput (BitVec w) :=
  ⟨i.data, i.validIn == 1#1, i.readyOut == 1#1,
    (s.previous_sourceClk == 0#1) && (i.sourceClk == 1#1),
    (s.previous_sinkClk == 0#1) && (i.sinkClk == 1#1), i.reset == 1#1⟩
def $t.ResetConsistent {w : Nat} (s : $t.State w) : Prop :=
  s.previous_reset = 1#1 → $t.view s = Spec.cdcInitial 0#w

theorem ${t}_bit_low (b : BitVec 1) : (b == 1#1) = false ↔ b = 0#1 := by
  bv1_cases <;> decide

theorem ${t}_reset_free_binding {w : Nat} (s : $t.State w) (i : $t.In w)
    (resetFree : i.reset = 0#1) :
    $t.view ($t.stepIn s i) = Spec.cdcNext ($t.view s) ($t.input s i) 0#w := by
${[
    for (final name in [...controls, 'payload']) component(name)
  ].join()}
  exact Spec.cdcState_ext _ _ ${[
    for (final name in [...controls, 'payload']) 'h_$name'
  ].join(' ')}

theorem ${t}_binding {w : Nat} (s : $t.State w) (i : $t.In w)
    (consistent : $t.ResetConsistent s) :
    $t.view ($t.stepIn s i) = Spec.cdcNext ($t.view s) ($t.input s i) 0#w := by
  rcases BitVec.eq_zero_or_eq_one i.reset with hr | hr
  · exact ${t}_reset_free_binding s i hr
  · rcases BitVec.eq_zero_or_eq_one s.previous_reset with hp | hp
    · simp [$u, Spec.cdcInitial, hr, hp]
    · have clear := consistent hp
      $resetFields
      have b_payload : s.$payload = 0#w := congrArg (fun x => x.payload) clear
      simp [$u, Spec.cdcInitial, hr, hp,
        ${[
    for (final name in [...controls, 'payload']) 'b_$name'
  ].join(', ')}]

theorem ${t}_history {w : Nat} (s : $t.State w) (i : $t.In w) :
    ($t.stepIn s i).previous_sourceClk = i.sourceClk ∧
    ($t.stepIn s i).previous_sinkClk = i.sinkClk ∧
    ($t.stepIn s i).previous_reset = i.reset := by
  simp [$u]

theorem ${t}_consistent_next {w : Nat} (s : $t.State w) (i : $t.In w)
    (consistent : $t.ResetConsistent s) : $t.ResetConsistent ($t.stepIn s i) := by
  intro hr
  have reset := (${t}_history s i).2.2.symm.trans hr
  rw [${t}_binding s i consistent]
  simp [Spec.cdcNext, $t.input, reset]

theorem ${t}_initial_consistent {w : Nat} : $t.ResetConsistent ($t.init : $t.State w) := by
  simp [$t.ResetConsistent, $t.init]

theorem ${t}_io {w : Nat} (s : $t.State w) (i : $t.In w) (resetFree : i.reset = 0#1) :
    ((($t.cycleIn s i).out).readyIn == 1#1) = Spec.cdcReady ($t.view s).control ∧
    ((($t.cycleIn s i).out).validOut == 1#1) = Spec.cdcValid ($t.view s).control ∧
    (($t.cycleIn s i).out).dataOut = ($t.view s).payload := by
  generalize h0 : s.${field('request')} = b0
  generalize h1 : s.${field('acknowledge2')} = b1
  generalize h2 : s.${field('request2')} = b2
  generalize h3 : s.${field('acknowledge')} = b3
  bv1_cases <;> simp_all [$u]

theorem ${t}_evolves {w : Nat} (states : Nat → $t.State w) (inputs : Nat → $t.In w)
    (steps : ∀ t, states (t + 1) = $t.stepIn (states t) (inputs t))
    (consistent : ∀ t, $t.ResetConsistent (states t)) :
    ∀ t, $t.view (states (t + 1)) = Spec.cdcNext ($t.view (states t)) ($t.input (states t) (inputs t)) 0#w := by
  intro t
  rw [steps]
  exact ${t}_binding _ _ (consistent t)

theorem ${t}_initial_invariant {w : Nat} : ($t.view ($t.init : $t.State w)).control.Invariant := by
  simp [$t.view, $t.init, Spec.CDCControl.Invariant]

theorem ${t}_valid_next {w : Nat} (s : $t.State w) (i : $t.In w)
    (consistent : $t.ResetConsistent s) (invariant : ($t.view s).control.Invariant) :
    $t.ResetConsistent ($t.stepIn s i) ∧ ($t.view ($t.stepIn s i)).control.Invariant := by
  constructor
  · exact ${t}_consistent_next s i consistent
  · rw [${t}_binding s i consistent]
    exact Spec.cdc_next_invariant _ _ _ invariant

theorem ${t}_run_valid {w : Nat} (s : $t.State w) (inputs : List ($t.In w))
    (consistent : $t.ResetConsistent s) (invariant : ($t.view s).control.Invariant) :
    $t.ResetConsistent ($t.runState s inputs) ∧ ($t.view ($t.runState s inputs)).control.Invariant := by
  induction inputs generalizing s with
  | nil => simpa [$t.runState] using And.intro consistent invariant
  | cons i rest ih =>
    have next := ${t}_valid_next s i consistent invariant
    simpa [$t.runState, List.foldl_cons] using ih ($t.stepIn s i) next.1 next.2

def $t.accepted {w : Nat} (s : $t.State w) (i : $t.In w) : List (BitVec w) :=
  if s.previous_sourceClk = 0#1 ∧ i.sourceClk = 1#1 ∧ i.reset = 0#1 ∧
    i.validIn = 1#1 ∧ ($t.cycleIn s i).out.readyIn = 1#1 then [i.data] else []
def $t.emitted {w : Nat} (s : $t.State w) (i : $t.In w) : List (BitVec w) :=
  if s.previous_sinkClk = 0#1 ∧ i.sinkClk = 1#1 ∧ i.reset = 0#1 ∧
    i.readyOut = 1#1 ∧ ($t.cycleIn s i).out.validOut = 1#1 then
      [($t.cycleIn s i).out.dataOut] else []

theorem ${t}_transfer_binding {w : Nat} (s : $t.State w) (i : $t.In w)
    (resetFree : i.reset = 0#1) :
    $t.accepted s i = Spec.cdcAccepted ($t.view s) ($t.input s i) ∧
    $t.emitted s i = Spec.cdcEmitted ($t.view s) ($t.input s i) := by
  have io := ${t}_io s i resetFree
  constructor
  · simp only [Spec.cdcAccepted, Spec.cdcAccept, $t.input, ← io.1]
    simp [$t.accepted, resetFree, Bool.and_eq_true, beq_iff_eq,
      and_assoc, and_comm, and_left_comm]
  · simp only [Spec.cdcEmitted, Spec.cdcEmit, $t.input, ← io.2.1, ← io.2.2]
    simp [$t.emitted, resetFree, Bool.and_eq_true, beq_iff_eq,
      and_assoc, and_comm, and_left_comm]

def $t.acceptedRun {w : Nat} : $t.State w → List ($t.In w) → List (BitVec w)
  | _, [] => []
  | s, i :: rest => $t.accepted s i ++ $t.acceptedRun ($t.stepIn s i) rest
def $t.emittedRun {w : Nat} : $t.State w → List ($t.In w) → List (BitVec w)
  | _, [] => []
  | s, i :: rest => $t.emitted s i ++ $t.emittedRun ($t.stepIn s i) rest

theorem ${t}_fifo {w : Nat} (s : $t.State w) (inputs : List ($t.In w))
    (consistent : $t.ResetConsistent s) (invariant : ($t.view s).control.Invariant)
    (resetFree : ∀ i ∈ inputs, i.reset = 0#1) :
    $t.emittedRun s inputs ++ Spec.cdcContents ($t.view ($t.runState s inputs)) =
      Spec.cdcContents ($t.view s) ++ $t.acceptedRun s inputs := by
  induction inputs generalizing s with
  | nil => simp [$t.emittedRun, $t.acceptedRun, $t.runState]
  | cons i rest ih =>
    have reset : i.reset = 0#1 := resetFree i (by simp)
    have next := ${t}_valid_next s i consistent invariant
    have tail := ih ($t.stepIn s i) next.1 next.2 (fun j hj => resetFree j (by simp [hj]))
    have one := Spec.cdc_conservation ($t.view s) ($t.input s i) 0#w invariant
      (by simp [$t.input, reset])
    rw [← ${t}_binding s i consistent, ← (${t}_transfer_binding s i reset).1,
      ← (${t}_transfer_binding s i reset).2] at one
    simp only [$t.runState, List.foldl_cons] at *
    simp only [$t.emittedRun, $t.acceptedRun, List.append_assoc]
    rw [tail, ← List.append_assoc, one, List.append_assoc]

${[
    for (final bounded in [false, true])
      '''
theorem ${t}_${bounded ? 'delivery_deadline' : 'fair_delivery'} {w : Nat} (states : Nat → $t.State w) (inputs : Nat → $t.In w)
    (start clockBound readyBound : Nat)
    (steps : ∀ t, states (t + 1) = $t.stepIn (states t) (inputs t))
    (consistent : ∀ t, $t.ResetConsistent (states t))
    (invariant : ∀ t, ($t.view (states t)).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = 0#1)
    (accepted : $t.accepted (states start) (inputs start) = [(inputs start).data])
    (clock : ∀ t, start + 1 ≤ t → Spec.Within t clockBound (fun u =>
      (states u).previous_sinkClk = 0#1 ∧ (inputs u).sinkClk = 1#1))
    (receiver : ∀ t, start + 1 ≤ t →
      (Spec.cdcTrace (fun u => $t.view (states u))
        (fun u => $t.input (states u) (inputs u))).Pending (start + 1) t →
      ($t.cycleIn (states t) (inputs t)).out.validOut = 1#1 →
      Spec.Within t readyBound (fun u => (states u).previous_sinkClk = 0#1 ∧
        (inputs u).sinkClk = 1#1 ∧ (inputs u).readyOut = 1#1)) :
    ∃ t, start < t ∧ ${bounded ? 't ≤ start + 1 + 2 * (clockBound + 1) + readyBound ∧ ' : ''}$t.emitted (states t) (inputs t) = [(inputs start).data] := by
  let reference := fun t => $t.input (states t) (inputs t)
  have reset (t : Nat) : (reference t).reset = false := by simp [reference, $t.input, resetFree]
  have evolution := ${t}_evolves states inputs steps consistent
  have ha : Spec.cdcAccept ($t.view (states start)).control (reference start).valid
      (reference start).sourceEdge = true := by
    have h := (${t}_transfer_binding (states start) (inputs start) (resetFree start)).1.symm.trans accepted
    change Spec.cdcAccepted ($t.view (states start)) (reference start) = [(reference start).data] at h
    cases hb : Spec.cdcAccept ($t.view (states start)).control (reference start).valid
        (reference start).sourceEdge <;> simp [Spec.cdcAccepted, reset, hb] at h ⊢
  obtain ⟨t, ht, deadline, fire, payload⟩ := Spec.cdc_clock_accepted_deadline
    (fun u => $t.view (states u)) reference 0#w evolution invariant reset ha
    (fun u hu => by
      obtain ⟨v, huv, deadline, active⟩ := clock u hu
      exact ⟨v, huv, deadline, by simpa [reference, $t.input, Bool.and_eq_true, beq_iff_eq] using active⟩)
    (fun u hu hp hv => by
      have valid : ($t.cycleIn (states u) (inputs u)).out.validOut = 1#1 := by
        have h := (${t}_io (states u) (inputs u) (resetFree u)).2.1.trans hv
        simpa only [beq_iff_eq] using h
      obtain ⟨v, huv, deadline, edge, clk, ready⟩ := receiver u hu hp valid
      exact ⟨v, huv, deadline, by simp [Spec.cdcTrace, reference, $t.input,
        edge, clk, ready]⟩)
  have emitted : Spec.cdcEmit ($t.view (states t)).control (reference t).ready
      (reference t).sinkEdge = true := by
    simpa [Spec.cdcTrace, Spec.RVTrace.Transfer, Spec.cdcEmit, reset,
      Bool.and_eq_true, and_assoc, and_comm, and_left_comm] using fire
  refine ⟨t, ht, ${bounded ? 'deadline, ' : ''}?_⟩
  rw [(${t}_transfer_binding (states t) (inputs t) (resetFree t)).2]
  change Spec.cdcEmitted ($t.view (states t)) (reference t) = [(reference start).data]
  simp [Spec.cdcEmitted, reset, emitted, payload]
'''
  ].join('\n')}

${[
    for (final bounded in [false, true])
      '''
theorem ${t}_${bounded ? 'capacity_deadline' : 'capacity_return'} {w : Nat} (states : Nat → $t.State w) (inputs : Nat → $t.In w)
    (start bound : Nat)
    (steps : ∀ t, states (t + 1) = $t.stepIn (states t) (inputs t))
    (consistent : ∀ t, $t.ResetConsistent (states t))
    (invariant : ∀ t, ($t.view (states t)).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = 0#1)
    (idle : Spec.cdcOccupied ($t.view (states start)).control = false)
    (clock : ∀ t, start ≤ t → Spec.Within t bound (fun u =>
      (states u).previous_sourceClk = 0#1 ∧ (inputs u).sourceClk = 1#1)) :
    ∃ t, start ≤ t ∧ ${bounded ? 't ≤ start + 2 * (bound + 1) ∧ ' : ''}($t.cycleIn (states t) (inputs t)).out.readyIn = 1#1 := by
  obtain ⟨t, ht, deadline, ready⟩ := Spec.cdc_clock_capacity_deadline (fun u => $t.view (states u))
    (fun u => $t.input (states u) (inputs u)) 0#w
    (${t}_evolves states inputs steps consistent) invariant
    (fun u => by simp [$t.input, resetFree]) idle
    (fun u hu => by
      obtain ⟨v, huv, deadline, active⟩ := clock u hu
      exact ⟨v, huv, deadline, by simpa [$t.input, Bool.and_eq_true, beq_iff_eq] using active⟩)
  have actual := (${t}_io (states t) (inputs t) (resetFree t)).1.trans ready
  exact ⟨t, ht, ${bounded ? 'deadline, ' : ''}by simpa only [beq_iff_eq] using actual⟩
'''
  ].join('\n')}

theorem ${t}_roundtrip_deadline {w : Nat} (states : Nat → $t.State w) (inputs : Nat → $t.In w)
    (start sinkBound sourceBound readyBound : Nat)
    (steps : ∀ t, states (t + 1) = $t.stepIn (states t) (inputs t))
    (consistent : ∀ t, $t.ResetConsistent (states t))
    (invariant : ∀ t, ($t.view (states t)).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = 0#1)
    (accepted : $t.accepted (states start) (inputs start) = [(inputs start).data])
    (sinkClock : ∀ t, start + 1 ≤ t → Spec.Within t sinkBound (fun u =>
      (states u).previous_sinkClk = 0#1 ∧ (inputs u).sinkClk = 1#1))
    (sourceClock : ∀ t, start + 1 ≤ t → Spec.Within t sourceBound (fun u =>
      (states u).previous_sourceClk = 0#1 ∧ (inputs u).sourceClk = 1#1))
    (receiver : ∀ t, start + 1 ≤ t →
      (Spec.cdcTrace (fun u => $t.view (states u))
        (fun u => $t.input (states u) (inputs u))).Pending (start + 1) t →
      ($t.cycleIn (states t) (inputs t)).out.validOut = 1#1 →
      Spec.Within t readyBound (fun u => (states u).previous_sinkClk = 0#1 ∧
        (inputs u).sinkClk = 1#1 ∧ (inputs u).readyOut = 1#1)) :
    ∃ delivered returned, start < delivered ∧
      delivered ≤ start + 1 + 2 * (sinkBound + 1) + readyBound ∧
      $t.emitted (states delivered) (inputs delivered) = [(inputs start).data] ∧
      delivered + 1 ≤ returned ∧ returned ≤ delivered + 1 + 2 * (sourceBound + 1) ∧
      returned ≤ start + 2 + 2 * (sinkBound + 1) + readyBound + 2 * (sourceBound + 1) ∧
      ($t.cycleIn (states returned) (inputs returned)).out.readyIn = 1#1 := by
  let reference := fun t => $t.input (states t) (inputs t)
  have reset (t : Nat) : (reference t).reset = false := by simp [reference, $t.input, resetFree]
  have ha : Spec.cdcAccept ($t.view (states start)).control (reference start).valid
      (reference start).sourceEdge = true := by
    have h := (${t}_transfer_binding (states start) (inputs start) (resetFree start)).1.symm.trans accepted
    change Spec.cdcAccepted ($t.view (states start)) (reference start) = [(reference start).data] at h
    cases hb : Spec.cdcAccept ($t.view (states start)).control (reference start).valid
        (reference start).sourceEdge <;> simp [Spec.cdcAccepted, reset, hb] at h ⊢
  obtain ⟨d, r, hd, deadline, fire, payload, hr, returnedBound, total, ready⟩ :=
    Spec.cdc_clock_roundtrip_deadline (fun u => $t.view (states u)) reference 0#w
      (${t}_evolves states inputs steps consistent) invariant reset ha
      (fun u hu => by
        obtain ⟨v, huv, deadline, active⟩ := sinkClock u hu
        exact ⟨v, huv, deadline, by simpa [reference, $t.input, Bool.and_eq_true, beq_iff_eq] using active⟩)
      (fun u hu => by
        obtain ⟨v, huv, deadline, active⟩ := sourceClock u hu
        exact ⟨v, huv, deadline, by simpa [reference, $t.input, Bool.and_eq_true, beq_iff_eq] using active⟩)
      (fun u hu hp hv => by
        have valid : ($t.cycleIn (states u) (inputs u)).out.validOut = 1#1 := by
          have h := (${t}_io (states u) (inputs u) (resetFree u)).2.1.trans hv
          simpa only [beq_iff_eq] using h
        obtain ⟨v, huv, deadline, edge, clk, ready⟩ := receiver u hu hp valid
        exact ⟨v, huv, deadline, by simp [Spec.cdcTrace, reference, $t.input, edge, clk, ready]⟩)
  have emitted := (Spec.cdc_transfer_iff (fun u => $t.view (states u)) reference d (reset d)).mp fire
  have actual := (${t}_io (states r) (inputs r) (resetFree r)).1.trans ready
  refine ⟨d, r, hd, deadline, ?_, hr, returnedBound, total, by simpa only [beq_iff_eq] using actual⟩
  rw [(${t}_transfer_binding (states d) (inputs d) (resetFree d)).2]
  change Spec.cdcEmitted ($t.view (states d)) (reference d) = [(reference start).data]
  simp [Spec.cdcEmitted, reset, emitted, payload]

#kernel_checked Spec.cdcControl_laws
#kernel_checked Spec.cdc_conservation
#kernel_checked Spec.cdc_run_conservation
#kernel_checked Spec.cdc_payload_owned
#kernel_checked Spec.cdc_reset_cancels
#kernel_checked Spec.cdc_release_hold
#kernel_checked Spec.cdc_accepted_progress
#kernel_checked Spec.cdc_request_settles
#kernel_checked Spec.cdc_fair_pending_progress
#kernel_checked Spec.cdc_acknowledge_settles
#kernel_checked Spec.cdc_capacity_returns
#kernel_checked Spec.register_event_capture_until
#kernel_checked Spec.two_stage_clock_within
#kernel_checked Spec.cdc_clock_pending_deadline
#kernel_checked Spec.cdc_clock_accepted_deadline
#kernel_checked Spec.cdc_clock_capacity_deadline
#kernel_checked Spec.cdc_clock_roundtrip_deadline
#kernel_checked ${t}_reset_free_binding
#kernel_checked ${t}_binding
#kernel_checked ${t}_history
#kernel_checked ${t}_consistent_next
#kernel_checked ${t}_initial_consistent
#kernel_checked ${t}_io
#kernel_checked ${t}_evolves
#kernel_checked ${t}_initial_invariant
#kernel_checked ${t}_run_valid
#kernel_checked ${t}_transfer_binding
#kernel_checked ${t}_fifo
#kernel_checked ${t}_fair_delivery
#kernel_checked ${t}_capacity_return
#kernel_checked ${t}_delivery_deadline
#kernel_checked ${t}_capacity_deadline
#kernel_checked ${t}_roundtrip_deadline
''';
}

Future<String> _replay(LeanModel model, List<Vector> vectors,
    {void Function(int index, Module module)? observe}) async {
  final inputs = <String, dynamic>{};
  for (final vector in vectors) {
    inputs.addAll(vector.inputValues);
    model.addVector({
      for (final entry in model.top.inputs.entries)
        entry.key: LogicValue.of(inputs[entry.key], width: entry.value.width)
    }, {
      for (final entry in model.top.outputs.entries)
        entry.key: vector.expectedOutputValues.containsKey(entry.key)
            ? LogicValue.of(vector.expectedOutputValues[entry.key],
                width: entry.value.width)
            : LogicValue.filled(entry.value.width, LogicValue.x)
    });
  }
  var index = 0;
  final observation = observe == null
      ? null
      : Simulator.postTick.listen((_) {
          if (index < vectors.length) {
            observe(index++, model.top);
          }
        });
  try {
    await SimCompare.checkFunctionalVector(model.top, vectors);
    if (observe != null) {
      expect(index, vectors.length);
    }
  } finally {
    await observation?.cancel();
  }
  expectSystemVerilogAgrees(model);
  return model.vectorGuards();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Every payload value and width shares the checked control/ownership model.
  test('toggle mailbox event bindings preserve ownership and coordinated reset',
      () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final width in [1, 8, 65]) {
      final model = await _model(width);
      hashes.add(model.topDefinition.contentHash);
      if (width == 1) {
        checks.add(model, _proofs(model),
            imports: const ['Rohd.Spec.CdcMailbox']);
      }
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  // Coincident edges read old state. Two crossing captures and a latest
  // permitted receiver response attain both deadlines, even with early offers.
  test('toggle mailbox attains clock-derived delivery and return deadlines',
      () async {
    final checks = LeanChecks();
    for (final (sourcePeriod, sinkPeriod, responseAt) in [
      (2, 2, 6),
      (4, 6, 24)
    ]) {
      final sourceBound = sourcePeriod - 1;
      final sinkBound = sinkPeriod - 1;
      final readyBound = responseAt - 2 * sinkPeriod - 1;
      final deliveryDeadline = 1 + 2 * (sinkBound + 1) + readyBound;
      final returnDeadline = deliveryDeadline + 1 + 2 * (sourceBound + 1);
      final vectors = [
        Vector({
          'sourceClk': 0,
          'sinkClk': 0,
          'reset': 0,
          'validIn': 0,
          'readyOut': 0,
          'data': 0
        }, {}),
        Vector({'reset': 1}, {'readyIn': 0, 'validOut': 0, 'dataOut': 0}),
        Vector({'reset': 0, 'validIn': 1, 'data': 5},
            {'readyIn': 1, 'validOut': 0, 'dataOut': 0}),
        for (var t = 0; t < returnDeadline; t++)
          Vector({
            'sourceClk': t % sourcePeriod < sourcePeriod ~/ 2 ? 1 : 0,
            'sinkClk': t % sinkPeriod < sinkPeriod ~/ 2 ? 1 : 0,
            'reset': 0,
            'validIn': 1,
            'readyOut': t >= responseAt - 1 ? 1 : 0,
            'data': t == 0 ? 5 : t + 9
          }, {
            'readyIn': t == returnDeadline - 1 ? 1 : 0,
            'validOut': t >= 2 * sinkPeriod && t < responseAt ? 1 : 0,
            'dataOut': 5
          })
      ];
      final sourceEdges = <bool>[];
      final sinkEdges = <bool>[];
      final receiverReady = <bool>[];
      final offered = <bool>[];
      final accepted = <int>[];
      final delivered = <int>[];
      final returned = <int>[];
      var previousSource = 0;
      var previousSink = 0;
      var previousReady = 0;
      var previousValid = 0;
      var previousData = 0;
      final model = await _model(8);
      final guards = await _replay(model, vectors, observe: (index, module) {
        if (index == 0) {
          return;
        }
        final source = module.input('sourceClk').value.toInt();
        final sink = module.input('sinkClk').value.toInt();
        final ready = module.output('readyIn').value.toInt();
        final valid = module.output('validOut').value.toInt();
        final data = module.output('dataOut').value.toInt();
        if (index >= 3) {
          final t = index - 3;
          final sourceEdge = previousSource == 0 && source == 1;
          final sinkEdge = previousSink == 0 && sink == 1;
          final receiving = module.input('readyOut').value.toInt() == 1;
          expect(module.input('reset').value.toInt(), 0);
          sourceEdges.add(sourceEdge);
          sinkEdges.add(sinkEdge);
          receiverReady.add(receiving);
          offered.add(previousValid == 1);
          if (sourceEdge &&
              previousReady == 1 &&
              module.input('validIn').value.toInt() == 1) {
            accepted.add(t);
            expect(module.input('data').value.toInt(), 5);
          }
          if (sinkEdge && receiving && previousValid == 1) {
            delivered.add(t);
            expect(previousData, 5);
          }
          if (delivered.isNotEmpty && ready == 1) {
            returned.add(t + 1);
          }
        }
        previousSource = source;
        previousSink = sink;
        previousReady = ready;
        previousValid = valid;
        previousData = data;
      });
      expect(accepted, [0]);
      expect(delivered, [deliveryDeadline]);
      expect(returned.first, returnDeadline,
          reason: 'Readiness is observed in state t + 1 after the last edge.');
      for (final (edges, bound) in [
        (sourceEdges, sourceBound),
        (sinkEdges, sinkBound)
      ]) {
        for (var t = 1; t + bound < edges.length; t++) {
          expect(
              [for (var u = t; u <= t + bound; u++) edges[u]], contains(true),
              reason: 'An actual sampling edge must respond by t + B.');
        }
      }
      for (var t = 1; t < offered.length; t++) {
        if (offered[t]) {
          expect([
            for (var u = t; u <= t + readyBound && u < sinkEdges.length; u++)
              sinkEdges[u] && receiverReady[u]
          ], contains(true),
              reason: 'A ready pulse counts only on a receiver edge.');
        }
      }
      checks.add(model, guards);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Different clock rates, stalled output, early next offers, and reset during
  // an outstanding request must preserve exactly one owner of each payload.
  test('toggle mailbox replays delivery cancellation and fresh epoch recovery',
      () async {
    Vector event(Map<String, dynamic> inputs, int ready, int valid, int data) =>
        Vector(inputs, {'readyIn': ready, 'validOut': valid, 'dataOut': data});
    final vectors = [
      Vector({
        'sourceClk': 0,
        'sinkClk': 0,
        'reset': 0,
        'validIn': 0,
        'readyOut': 0,
        'data': 0
      }, {}),
      event({'reset': 1}, 0, 0, 0),
      event({'reset': 0, 'validIn': 1, 'data': 5}, 1, 0, 0),
      event({'sourceClk': 1}, 0, 0, 5),
      event({'data': 9}, 0, 0, 5),
      event({'sourceClk': 0}, 0, 0, 5),
      event({'sourceClk': 1}, 0, 0, 5),
      event({'sinkClk': 1}, 0, 0, 5),
      event({'sinkClk': 0}, 0, 0, 5),
      event({'sinkClk': 1}, 0, 1, 5),
      event({'data': 77}, 0, 1, 5),
      event({'sinkClk': 0, 'readyOut': 1}, 0, 1, 5),
      event({'sinkClk': 1}, 0, 0, 5),
      event({'sourceClk': 0}, 0, 0, 5),
      event({'sourceClk': 1}, 0, 0, 5),
      event({'sourceClk': 0}, 0, 0, 5),
      event({'sourceClk': 1}, 1, 0, 5),
      event({'sourceClk': 0, 'data': 9}, 1, 0, 5),
      event({'sourceClk': 1}, 0, 0, 9),
      event({'sinkClk': 0, 'readyOut': 0}, 0, 0, 9),
      event({'sinkClk': 1}, 0, 0, 9),
      event({'sinkClk': 0}, 0, 0, 9),
      event({'sinkClk': 1}, 0, 1, 9),
      event({'reset': 1}, 0, 0, 0),
      event({'reset': 0, 'data': 17}, 1, 0, 0),
      event({'data': 23}, 1, 0, 0),
      event({'sourceClk': 0, 'data': 17}, 1, 0, 0),
      event({'sourceClk': 1}, 0, 0, 17),
      event({'sinkClk': 0, 'readyOut': 1}, 0, 0, 17),
      event({'sinkClk': 1}, 0, 0, 17),
      event({'sinkClk': 0}, 0, 0, 17),
      event({'sinkClk': 1}, 0, 1, 17),
      event({'sinkClk': 0}, 0, 1, 17),
      event({'sinkClk': 1}, 0, 0, 17),
      event({'sourceClk': 0}, 0, 0, 17),
      event({'sourceClk': 1}, 0, 0, 17),
      event({'sourceClk': 0}, 0, 0, 17),
      event({'sourceClk': 1}, 1, 0, 17),
      event({'validIn': 0}, 1, 0, 17)
    ];
    final queued = <int>[];
    final accepted = <int>[];
    final delivered = <int>[];
    final canceled = <int>[];
    final inputs = <String, dynamic>{};
    var previousOutputs = <String, dynamic>{};
    var previousSource = 0;
    var previousSink = 0;
    var previousReset = 0;
    for (final vector in vectors) {
      inputs.addAll(vector.inputValues);
      if (inputs['reset'] == 1) {
        if (previousReset == 0) {
          canceled.addAll(queued);
          queued.clear();
        }
      } else {
        if (previousSource == 0 &&
            inputs['sourceClk'] == 1 &&
            inputs['validIn'] == 1 &&
            previousOutputs['readyIn'] == 1) {
          final data = inputs['data'] as int;
          accepted.add(data);
          queued.add(data);
        }
        if (previousSink == 0 &&
            inputs['sinkClk'] == 1 &&
            inputs['readyOut'] == 1 &&
            previousOutputs['validOut'] == 1) {
          expect(queued, isNotEmpty);
          final data = previousOutputs['dataOut'] as int;
          expect(data, queued.removeAt(0));
          delivered.add(data);
        }
      }
      expect(queued.length, lessThanOrEqualTo(1));
      previousOutputs = vector.expectedOutputValues;
      previousSource = inputs['sourceClk'] as int;
      previousSink = inputs['sinkClk'] as int;
      previousReset = inputs['reset'] as int;
    }
    expect(accepted, [5, 9, 17]);
    expect(delivered, [5, 17]);
    expect(canceled, [9]);
    expect(queued, isEmpty);
    final model = await _model(8);
    await (LeanChecks()..add(model, await _replay(model, vectors))).run();
    await Simulator.reset();

    final nested = await leanDutModel('MailboxHarness', {
      'sourceClk': 1,
      'sinkClk': 1,
      'reset': 1,
      'validIn': 1,
      'readyOut': 1,
      'data': 8
    }, (i) {
      final child = _Mailbox(i['sourceClk']!, i['sinkClk']!, i['reset']!,
          i['validIn']!, i['readyOut']!, i['data']!);
      return {for (final name in child.outputs.keys) name: child.output(name)};
    }, synthesizer: LeanSynthesizer(eventDriven: true, genericWidths: true));
    await (LeanChecks()..add(nested, await _replay(nested, vectors))).run();
  });

  // No edge accompanies assertion/release. A stale acknowledge synchronizer
  // must not be allowed to survive the coordinated asynchronous reset.
  test('toggle mailbox rejects a synchronously reset acknowledge crossing',
      () async {
    final model = await _model(8, badReset: true);
    final t = model.topName;
    final acknowledge2 = model.topDefinition.result.modelStateElements.entries
        .singleWhere((e) =>
            identical(e.value, model.top.output('acknowledge2').srcConnection))
        .key;
    final u =
        [...model.unfoldNames, '$t.stepIn', '$t.cycleIn', '$t.step'].join(', ');
    final result = await (LeanChecks()..add(model, '''
theorem bad_reset_assertion {w : Nat} (s : $t.State w) (i : $t.In w)
    (clock : i.sourceClk = 0#1) (previous : s.previous_sourceClk = 0#1)
    (reset : i.reset = 1#1) (history : s.previous_reset = 0#1) :
    ($t.stepIn s i).$acknowledge2 = 0#1 := by
  simp [$u, clock, previous, reset, history]
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('unsolved goals'));
    expect(result.output, isNot(contains('Unknown identifier')));
  });
}
