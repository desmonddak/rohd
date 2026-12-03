// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_typed_elastic_test.dart
// Heterogeneous elastic stages and interacting symbolic width regions.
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
const _k = LeanWidthExpr.parameter('K');
const _l = LeanWidthExpr.parameter('L');

class _TypedElastic extends Module {
  final int paddingWidth;
  final int resultWidth;
  final int offset;
  late final Const padding;
  late final BusSubset window;

  _TypedElastic(Logic clk, Logic reset, Logic valid, Logic ready, Logic data,
      this.paddingWidth, this.resultWidth, this.offset)
      : super(definitionName: 'TypedElastic') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    valid = addInput('valid', valid);
    ready = addInput('ready', ready);
    data = addInput('data', data, width: data.width);
    final middle = addOutput('middle', width: data.width + paddingWidth);
    final middleValid = addOutput('middleValid');
    final result = addOutput('result', width: resultWidth);
    final resultValid = addOutput('resultValid');
    final readyIn = addOutput('readyIn');
    final secondReady = ~resultValid | ready;
    readyIn <= ~middleValid | secondReady;
    padding = Const(0, width: paddingWidth);
    middleValid <= flop(clk, valid, en: readyIn, reset: reset);
    middle <=
        flop(clk, ~[data, padding].concat(), en: readyIn & valid, reset: reset);
    window = BusSubset(middle, offset, offset + resultWidth - 1);
    resultValid <= flop(clk, middleValid, en: secondReady, reset: reset);
    result <=
        flop(clk, window.subset, en: secondReady & middleValid, reset: reset);
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('data').width,
        'V': paddingWidth,
        'K': resultWidth,
        'L': offset
      }, widths: {
        input('data'): _w,
        padding: _v,
        output('middle'): _v + _w,
      }, slices: {
        window: const LeanSlice(start: _l, length: _k)
      }, widthEqualityProof: 'omega');
}

class _TypedHarness extends Module {
  late final _TypedElastic child;

  _TypedHarness(int w, int v, int k, int l, Logic clock)
      : super(definitionName: 'TypedElasticHarness') {
    final clk = addInput('clk', clock);
    final reset = addInput('reset', Logic());
    final valid = addInput('valid', Logic());
    final ready = addInput('ready', Logic());
    final data = addInput('data', Logic(width: w), width: w);
    child = _TypedElastic(clk, reset, valid, ready, data, v, k, l);
    for (final port in child.outputs.entries) {
      addOutput(port.key, width: port.value.width) <= port.value;
    }
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('data').width,
        'V': child.paddingWidth,
        'K': child.resultWidth,
        'L': child.offset
      }, widths: {
        input('data'): _w
      }, children: {
        child: {'W': _w, 'V': _v, 'K': _k, 'L': _l}
      });
}

LeanSynthesizer _synthesizer() => LeanSynthesizer(
    parameterization: (m) => switch (m) {
          _TypedElastic() => m.parameters(),
          _TypedHarness() => m.parameters(),
          _ => null
        });

String _proofs(LeanModel model, {bool wrongSlice = false}) {
  final t = model.topName;
  final elements = model.topDefinition.result.modelStateElements;
  String field(String name) => elements.entries
      .singleWhere(
          (e) => identical(e.value, model.top.output(name).srcConnection))
      .key;
  final middle = field('middle');
  final middleValid = field('middleValid');
  final result = field('result');
  final resultValid = field('resultValid');
  final definitions = [
    ...model.unfoldNames,
    '$t.view',
    '$t.stages',
    '$t.offer',
    'Spec.RVStages.next',
    'Spec.RVStages.step',
    'Spec.RVStages.ready',
    'Spec.RVStages.output',
    'Spec.RVStages.clear',
    'Spec.RVStages.eval'
  ].join(', ');
  return '''
def $t.offer {α : Type} (valid : BitVec 1) (data : α) : Option α :=
  if valid = 1#1 then some data else none

theorem ${t}_offer_some {α : Type} (valid : BitVec 1) (data expected : α) :
    $t.offer valid data = some expected ↔ valid = 1#1 ∧ data = expected := by
  by_cases hv : valid = 1#1 <;> simp [$t.offer, hv]

def $t.stages (W V K L : Nat) : Spec.RVStages (BitVec W) (BitVec K) :=
  .stage (fun data => BitVec.cast (by omega : W + V = V + W) (~~~(data ++ 0#V)))
    (.stage (fun data => BitVec.extractLsb' ${wrongSlice ? '0' : 'L'} K data) .done)

def $t.view {W V K L : Nat} (s : $t.State W V K L) : ($t.stages W V K L).Slots :=
  ($t.offer s.$middleValid s.$middle, $t.offer s.$resultValid s.$result, ())

theorem ${t}_region {W V K L : Nat} :
    $t.Valid W V K L ↔ 0 < W ∧ 0 < V ∧ 0 < K ∧ L + K ≤ W + V := by
  simp only [$t.Valid]
  omega

theorem ${t}_binding {W V K L : Nat} (h : $t.Valid W V K L)
    (s : $t.State W V K L) (clk reset valid ready : BitVec 1) (data : BitVec W) :
    (($t.out h s clk reset valid ready data).readyIn == 1#1) =
        ($t.stages W V K L).ready ($t.view s) (ready == 1#1) ∧
    $t.offer ($t.out h s clk reset valid ready data).resultValid
        ($t.out h s clk reset valid ready data).result =
      ($t.stages W V K L).output ($t.view s) ($t.offer valid data) ∧
    $t.view ($t.step h s clk reset valid ready data) =
      ($t.stages W V K L).next ($t.view s) ($t.offer valid data)
        (ready == 1#1) (reset == 1#1) := by
  cases s
  bv1_cases <;> simp [$definitions] <;> rfl

def $t.slots {W V K L : Nat} (s : $t.State W V K L) : List (Option (BitVec K)) :=
  ($t.stages W V K L).complete ($t.view s)

theorem ${t}_normalized {W V K L : Nat} (h : $t.Valid W V K L)
    (s : $t.State W V K L) (clk reset valid ready : BitVec 1) (data : BitVec W) :
    $t.slots ($t.step h s clk reset valid ready data) =
      Spec.rvNext ($t.slots s) (($t.offer valid data).map ($t.stages W V K L).eval)
        (ready == 1#1) (reset == 1#1) := by
  unfold $t.slots
  rw [(${t}_binding h s clk reset valid ready data).2.2, Spec.RVStages.next_refines]

def $t.emitted {W V K L : Nat} (h : $t.Valid W V K L) :
    $t.State W V K L → List ($t.In W V K L) → List (BitVec K)
  | _, [] => []
  | s, i :: rest =>
    (if i.ready == 1#1 then
      ($t.offer ($t.out h s i.clk i.reset i.valid i.ready i.data).resultValid
        ($t.out h s i.clk i.reset i.valid i.ready i.data).result).toList else []) ++
      $t.emitted h ($t.step h s i.clk i.reset i.valid i.ready i.data) rest

def $t.accepted {W V K L : Nat} (h : $t.Valid W V K L) :
    $t.State W V K L → List ($t.In W V K L) → List (BitVec K)
  | _, [] => []
  | s, i :: rest =>
    (if ($t.out h s i.clk i.reset i.valid i.ready i.data).readyIn == 1#1 then
      (($t.offer i.valid i.data).map ($t.stages W V K L).eval).toList else []) ++
      $t.accepted h ($t.step h s i.clk i.reset i.valid i.ready i.data) rest

theorem ${t}_fifo {W V K L : Nat} (h : $t.Valid W V K L)
    (s : $t.State W V K L) (inputs : List ($t.In W V K L))
    (resetFree : ∀ i ∈ inputs, i.reset = 0#1) :
    $t.emitted h s inputs ++ Spec.rvContents ($t.slots
        (inputs.foldl (fun s i => $t.step h s i.clk i.reset i.valid i.ready i.data) s)) =
      Spec.rvContents ($t.slots s) ++ $t.accepted h s inputs := by
  induction inputs generalizing s with
  | nil => simp [$t.emitted, $t.accepted]
  | cons i rest ih =>
    have reset := resetFree i (by simp)
    have tail := ih ($t.step h s i.clk i.reset i.valid i.ready i.data)
      (fun j hj => resetFree j (by simp [hj]))
    have binding := ${t}_binding h s i.clk i.reset i.valid i.ready i.data
    have one := Spec.RVStages.conservation ($t.stages W V K L) ($t.view s)
      ($t.offer i.valid i.data) (i.ready == 1#1)
    have next := binding.2.2
    have resetBool : (i.reset == 1#1) = false := by simp [reset]
    simp only [Spec.RVStages.next, resetBool, Bool.false_eq_true,
      ↓reduceIte] at next
    rw [← next, ← binding.1, ← binding.2.1] at one
    simp only [$t.emitted, $t.accepted, List.foldl_cons, List.append_assoc]
    rw [tail, ← List.append_assoc]
    change _ ++ Spec.rvContents (($t.stages W V K L).complete
      ($t.view ($t.step h s i.clk i.reset i.valid i.ready i.data))) ++ _ = _
    rw [one, List.append_assoc]
    rfl

theorem ${t}_delivery {W V K L : Nat} (h : $t.Valid W V K L)
    (states : Nat → $t.State W V K L) (inputs : Nat → $t.In W V K L)
    (start bound : Nat) (x : BitVec W)
    (steps : ∀ t, states (t + 1) =
      $t.step h (states t) (inputs t).clk (inputs t).reset (inputs t).valid (inputs t).ready (inputs t).data)
    (resetFree : ∀ t, (inputs t).reset = 0#1)
    (response : ∀ t, start ≤ t →
      ($t.out h (states t) (inputs t).clk (inputs t).reset (inputs t).valid (inputs t).ready (inputs t).data).resultValid = 1#1 →
      Spec.Within t bound (fun u => (inputs u).ready = 1#1))
    (offer : (inputs start).valid = 1#1 ∧ (inputs start).data = x)
    (accept : ($t.out h (states start) (inputs start).clk (inputs start).reset
      (inputs start).valid (inputs start).ready (inputs start).data).readyIn = 1#1) :
    ∃ t, start < t ∧ t ≤ start + 2 * (bound + 1) ∧
      ($t.out h (states t) (inputs t).clk (inputs t).reset (inputs t).valid (inputs t).ready (inputs t).data).resultValid = 1#1 ∧
      ($t.out h (states t) (inputs t).clk (inputs t).reset (inputs t).valid (inputs t).ready (inputs t).data).result =
        ($t.stages W V K L).eval x ∧ (inputs t).ready = 1#1 := by
  have binding (t : Nat) := ${t}_binding h (states t) (inputs t).clk (inputs t).reset
    (inputs t).valid (inputs t).ready (inputs t).data
  obtain ⟨t, ht, deadline, payload, ready⟩ := Spec.RVStages.accepted_deadline
    (start := start) (bound := bound) (x := x)
    ($t.stages W V K L) (fun t => $t.view (states t))
    (fun t => $t.offer (inputs t).valid (inputs t).data)
    (fun t => (inputs t).ready == 1#1)
    (fun t => by simpa [steps, Spec.RVStages.next, resetFree] using (binding t).2.2)
    (fun t ht y hy => by
      have actual := (binding t).2.1.trans hy
      have valid : ($t.out h (states t) (inputs t).clk (inputs t).reset
        (inputs t).valid (inputs t).ready (inputs t).data).resultValid = 1#1 := by
        exact (${t}_offer_some _ _ _).mp actual |>.1
      simpa only [beq_iff_eq] using response t ht valid)
    (by simp [$t.stages, Spec.RVStages.depth]) (by simp [$t.offer, offer.1, offer.2])
    (by simpa [accept] using (binding start).1.symm)
  have actual := (binding t).2.1.trans payload
  have observed : ($t.out h (states t) (inputs t).clk (inputs t).reset
      (inputs t).valid (inputs t).ready (inputs t).data).resultValid = 1#1 ∧
      ($t.out h (states t) (inputs t).clk (inputs t).reset
      (inputs t).valid (inputs t).ready (inputs t).data).result = ($t.stages W V K L).eval x := by
    exact (${t}_offer_some _ _ _).mp actual
  exact ⟨t, ht, deadline, observed.1, observed.2, by simpa only [beq_iff_eq] using ready⟩

#kernel_checked ${t}_region
#kernel_checked ${t}_binding
#kernel_checked ${t}_normalized
#kernel_checked ${t}_fifo
#kernel_checked ${t}_delivery
#kernel_checked Spec.RVStages.next_refines
#kernel_checked Spec.RVStages.run_conservation
#kernel_checked Spec.RVStages.output_stable
#kernel_checked Spec.RVStages.accepted_deadline
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Every binding quantifies over the entire region, not just its seed shape.
  test('heterogeneous elastic stages prove interacting symbolic widths',
      () async {
    final checks = LeanChecks();
    for (final (w, v, k, l) in [(1, 2, 1, 0), (8, 3, 5, 6), (65, 7, 17, 55)]) {
      final model = await leanModelOf(
          _TypedElastic(
              Logic(), Logic(), Logic(), Logic(), Logic(width: w), v, k, l),
          synthesizer: _synthesizer());
      checks
          .add(model, _proofs(model), imports: const ['Rohd.Spec.ReadyValid']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Transactions cross unequal widths, stall, and survive bubbles. A reset
  // cancels only in-flight items; each reset-free accepted item meets depth*3.
  test('heterogeneous elastic stages replay deadlines reset and hierarchy',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      for (final (w, v, k, l) in [
        (1, 2, 1, 0),
        (8, 3, 5, 6),
        (65, 7, 17, 55)
      ]) {
        final clock = SimpleClockGenerator(10).clk;
        final model = await leanModelOf(
            nested
                ? _TypedHarness(w, v, k, l, clock)
                : _TypedElastic(
                    clock, Logic(), Logic(), Logic(), Logic(width: w), v, k, l),
            synthesizer: _synthesizer());
        final queued = <(BigInt, int)>[];
        var accepted = 0;
        var delivered = 0;
        var canceled = 0;
        var stalled = 0;
        final consumerReady = <bool>[];
        BigInt transform(BigInt value) =>
            ((~(value << v) & ((BigInt.one << (w + v)) - BigInt.one)) >> l) &
            ((BigInt.one << k) - BigInt.one);
        final guards = await leanCosimTrace(model, clock, (cycle) {
          if (cycle > 0) {
            final previous = model.vectors.last;
            final t = cycle - 1;
            final reset = previous.inputs['reset']!.toInt() == 1;
            final ready = previous.inputs['ready']!.toInt() == 1;
            consumerReady.add(ready);
            if (reset) {
              canceled += queued.length;
              queued.clear();
            } else {
              if (previous.outputs['resultValid']!.toInt() == 1) {
                if (ready) {
                  expect(queued, isNotEmpty);
                  final (result, at) = queued.removeAt(0);
                  expect(previous.outputs['result']!.toBigInt(), result);
                  expect(t, greaterThan(at));
                  expect(t, lessThanOrEqualTo(at + 2 * (2 + 1)));
                  delivered++;
                } else {
                  stalled++;
                }
              }
              if (previous.inputs['valid']!.toInt() == 1 &&
                  previous.outputs['readyIn']!.toInt() == 1) {
                queued.add((transform(previous.inputs['data']!.toBigInt()), t));
                accepted++;
              }
            }
            expect(queued.length, lessThanOrEqualTo(2));
          }
          final reset = cycle < 2 || cycle == 12;
          final value = (BigInt.from(accepted + 1) *
                  ((BigInt.one << (w - 1)) | BigInt.one)) &
              ((BigInt.one << w) - BigInt.one);
          model
            ..driveInput('reset', LogicValue.ofInt(reset ? 1 : 0, 1))
            ..driveInput(
                'valid', LogicValue.ofInt(!reset && cycle < 26 ? 1 : 0, 1))
            ..driveInput(
                'ready', LogicValue.ofInt(!reset && cycle % 3 == 0 ? 1 : 0, 1))
            ..driveInput('data', LogicValue.ofBigInt(value, w));
        });
        for (var t = 2; t < 37; t++) {
          if (t <= 12 && 12 <= t + 2) {
            continue;
          }
          expect(consumerReady.sublist(t, t + 3), contains(true),
              reason: 'Every consumed reset-free response window has B = 2.');
        }
        expect(delivered, greaterThan(0));
        expect(stalled, greaterThan(0));
        expect(canceled, greaterThan(0));
        expect(accepted, delivered + canceled);
        expect(queued, isEmpty);
        checks.add(model, guards, suffix: 'Replay');
        expectSystemVerilogAgrees(model, clk: clock);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // A different slice can agree for some values but not for the symbolic
  // region. Reject it as a behavioral error, not a malformed Lean statement.
  test('heterogeneous elastic binding rejects an incorrect intermediate slice',
      () async {
    final model = await leanModelOf(
        _TypedElastic(
            Logic(), Logic(), Logic(), Logic(), Logic(width: 8), 3, 5, 6),
        synthesizer: _synthesizer());
    final result = await (LeanChecks()
          ..add(
              model,
              _proofs(model, wrongSlice: true)
                  .split('\ndef ${model.topName}.slots')
                  .first,
              imports: const ['Rohd.Spec.ReadyValid']))
        .build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('not definitionally equal'));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });
}
