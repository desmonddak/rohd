// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_register_regions_test.dart
// All-width register laws across enable and reset parameter regions.
//
// 2026 December 1
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

typedef _Configuration = ({
  bool enable,
  bool reset,
  bool asynchronous,
  bool signalValue,
});

final _configurations = [
  for (final enable in [false, true]) ...[
    (enable: enable, reset: false, asynchronous: false, signalValue: false),
    for (final asynchronous in [false, true])
      for (final signalValue in asynchronous ? [false] : [false, true])
        (
          enable: enable,
          reset: true,
          asynchronous: asynchronous,
          signalValue: signalValue
        ),
  ],
];

String _name(_Configuration c) => 'Register'
    '${c.enable ? '_Enable' : ''}'
    '${c.reset ? '_Reset' : ''}'
    '${c.asynchronous ? '_Async' : ''}'
    '${c.signalValue ? '_Value' : ''}';

Future<LeanModel> _register(_Configuration c, int width, {Logic? clk}) =>
    leanDutModel(
        _name(c),
        {
          'd': width,
          'clk': 1,
          if (c.enable) 'enable': 1,
          if (c.reset) 'reset': 1,
          if (c.signalValue) 'resetValue': width,
        },
        (i) => {
              'q': flop(i['clk']!, i['d']!,
                  en: i['enable'],
                  reset: i['reset'],
                  resetValue: c.signalValue ? i['resetValue'] : 1,
                  asyncReset: c.asynchronous)
            },
        synthesizer: LeanSynthesizer(genericWidths: true),
        signals: {if (clk != null) 'clk': clk});

String _proofs(LeanModel model, _Configuration c) {
  final t = model.topName;
  final ports = model.top.inputs.keys;
  final binders = [
    for (final port in ports)
      '($port : BitVec ${port == 'd' || port == 'resetValue' ? 'w' : '1'})'
  ].join(' ');
  final args = ports.join(' ');
  final enable = c.enable ? 'enable' : '1#1';
  final reset = c.reset ? 'reset' : '0#1';
  final value = c.signalValue ? 'resetValue' : '1#w';
  final observed =
      c.asynchronous ? 'if reset = 1#1 then $value else s.q' : 's.q';
  final next = 'Spec.registerNext s.q d $enable $reset $value';
  final edgeArgs = ports.map((port) => 'i.$port').join(' ');
  String field(String name) => switch (name) {
        'enable' => c.enable ? 'i.enable' : '1#1',
        'reset' => c.reset ? 'i.reset' : '0#1',
        _ => c.signalValue ? 'i.resetValue' : '1#w',
      };
  final fold = '(fun q (i : $t.In w) => Spec.registerNext q i.d '
      '${field('enable')} ${field('reset')} ${field('value')})';
  return '''
theorem ${t}_next {w : Nat} (s : $t.State w) $binders :
    ($t.step s $args).q = $next := by
  ${model.bv1CasesTactic(using: ['Spec.registerNext'])}

theorem ${t}_observed {w : Nat} (s : $t.State w) $binders :
    ($t.out s $args).q = $observed := by
  ${model.bv1CasesTactic()}

/-- Every input and every run length, including stalls and resets. -/
theorem ${t}_run {w : Nat} (s : $t.State w) (inputs : List ($t.In w)) :
    ($t.runState s inputs).q = inputs.foldl $fold s.q := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have hnext : ($t.stepIn s i).q =
        Spec.registerNext s.q i.d ${field('enable')} ${field('reset')} ${field('value')} := by
      simpa only [$t.stepIn, $t.cycleIn, $t.step] using
        (${t}_next s $edgeArgs)
    simpa only [$t.runState, List.foldl_cons, hnext] using ih ($t.stepIn s i)
#kernel_checked ${t}_next
#kernel_checked ${t}_observed
#kernel_checked ${t}_run
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  for (final configuration in _configurations) {
    // Ports are enumerated, but payload and synchronous reset-value widths
    // remain symbolic in both the transition and arbitrary-run theorems.
    test('${_name(configuration)} has all-width, arbitrary-run laws', () async {
      final texts = <String>{};
      final checks = LeanChecks();
      for (final width in [1, 2, 8, 65, 200]) {
        final clk = SimpleClockGenerator(10).clk;
        final model = await _register(configuration, width, clk: clk);
        final binding = LeanChecks()
          ..add(model, _proofs(model, configuration),
              imports: const ['Rohd.Spec.Sequential']);
        texts.add(binding.standaloneText);
        if (width == 1) {
          checks.addAll(binding);
        }
        if (width == 8) {
          checks.add(model, await leanRandomCosim(model, clk), suffix: 'Cosim');
          expectSystemVerilogAgrees(model, clk: clk);
        }
        await Simulator.reset();
      }
      expect(texts, hasLength(1));
      await checks.run();
    });
  }

  // Distinct arithmetic stages and independent stalls check old-state reads.
  // The unbounded latency theorem is intentionally restricted to free flow.
  test('computed pipelines compose with independent stalls and arbitrary runs',
      () async {
    final checks = LeanChecks();
    for (final (depth, width) in [(1, 1), (3, 65)]) {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanDutModel('ComputedPipeline$depth', {
        'clk': 1,
        'reset': 1,
        'data': width,
        for (var stage = 0; stage < depth; stage++) 'stall$stage': 1
      }, (i) {
        final pipeline = Pipeline(i['clk']!,
            stages: [
              for (var stage = 0; stage < depth; stage++)
                (p) => [p.get(i['data']!) < p.get(i['data']!) + (stage + 1)]
            ],
            reset: i['reset'],
            stalls: [
              for (var stage = 0; stage < depth; stage++) i['stall$stage']
            ]);
        return {'y': pipeline.get(i['data']!)};
      },
          signals: {'clk': clk},
          synthesizer: LeanSynthesizer(genericWidths: true));
      final t = model.topName;
      final elements = model.topDefinition.result.modelStateElements;
      final fields = [
        for (var stage = 1; stage <= depth; stage++)
          elements.entries
              .singleWhere((e) =>
                  e.value is Logic &&
                  (e.value as Logic).name == 'data_stage${stage}_i')
              .key
      ];
      final stalls =
          [for (var i = 0; i < depth; i++) '(stall$i : BitVec 1)'].join(' ');
      final args = [for (var i = 0; i < depth; i++) 'stall$i'].join(' ');
      final inputArgs = [for (var i = 0; i < depth; i++) 'i.stall$i'].join(' ');
      final stallList = [for (var i = 0; i < depth; i++) 'stall$i'].join(', ');
      final inputStalls =
          [for (var i = 0; i < depth; i++) 'i.stall$i'].join(', ');
      final freeStalls = List.filled(depth, '0#1').join(' ');
      final freeFields =
          [for (var i = 0; i < depth; i++) 'stall$i := 0#1'].join(', ');
      checks
        ..add(model, '''
  def $t.stages {w : Nat} (s : $t.State w) : List (BitVec w) :=
    [${fields.map((f) => 's.$f').join(', ')}]

  def $t.functions {w : Nat} (i : Nat) (a : BitVec w) : BitVec w :=
    a + BitVec.ofNat w (i + 1)

  theorem ${t}_next {w : Nat} (s : $t.State w)
      (clk reset : BitVec 1) (data : BitVec w) $stalls :
      $t.stages ($t.step s clk reset data $args) =
        Spec.pipelineComputeNext ($t.stages s) data $t.functions
          (fun j => ([$stallList].getD j 0#1) == 1#1)
          (reset == 1#1) (fun _ => 0#w) := by
    ${model.bv1CasesTactic(using: [
              '$t.stages',
              '$t.functions',
              'Spec.pipelineComputeNext'
            ])}

  theorem ${t}_run {w : Nat} (s : $t.State w) (inputs : List ($t.In w)) :
      $t.stages ($t.runState s inputs) =
        inputs.foldl (fun qs i =>
          Spec.pipelineComputeNext qs i.data $t.functions
            (fun j => ([$inputStalls].getD j 0#1) == 1#1)
            (i.reset == 1#1) (fun _ => 0#w)) ($t.stages s) := by
    apply Spec.runState_refines $t.stepIn _ $t.stages _ s inputs
    intro s i
    simpa only [$t.stepIn, $t.cycleIn, $t.step] using
      (${t}_next s i.clk i.reset i.data $inputArgs)

  theorem ${t}_latency {w : Nat} (s : $t.State w)
      (input : Nat → BitVec w) (time : Nat) :
      ($t.out ($t.runState s ((List.range (time + $depth)).map
        (fun k => ({ clk := 1#1, reset := 0#1, data := input k, $freeFields } : $t.In w))))
        1#1 0#1 (input (time + $depth)) $freeStalls).y =
          Spec.pipelineCompose $t.functions $depth (input time) := by
    change ($t.stages ($t.runState s _)).getLastD (input (time + $depth)) = _
    rw [${t}_run]
    simp only [List.foldl_map]
    have hr : ∀ qs : List (BitVec w), ∀ k : Nat,
        Spec.pipelineComputeNext qs (input k) $t.functions
          (fun j => ([${List.filled(depth, '0#1').join(', ')}].getD j 0#1) == 1#1)
          (0#1 == 1#1) (fun _ => 0#w) =
        Spec.pipelineComputeShift qs (input k) $t.functions := by
      intro qs k
      have hs : (fun j => ([${List.filled(depth, '0#1').join(', ')}].getD j 0#1) == 1#1) =
          (fun _ : Nat => false) := by
        funext j
        change ((List.replicate $depth (0#1)).getD j 0#1 == 1#1) = false
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      rw [hs]
      exact Spec.pipelineComputeNext_flow qs (input k) $t.functions _
    simp only [hr]
    rw [← Spec.pipelineComputeAdvance_fold]
    exact Spec.pipelineComputeAdvance_latency ($t.stages s) $t.functions input time
  #kernel_checked ${t}_next
  #kernel_checked ${t}_run
  #kernel_checked ${t}_latency
  #kernel_checked Spec.pipelineComputeNext_stage
  #kernel_checked Spec.pipelineComputeNext_length
  #kernel_checked Spec.pipelineComputeNext_hold
  #kernel_checked Spec.pipelineComputeSignal_latency
  ''', imports: const ['Rohd.Spec.Sequential'])
        ..add(model, await leanRandomCosim(model, clk), suffix: 'Cosim');
      expectSystemVerilogAgrees(model, clk: clk);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Induction proves the unbounded-depth specification. Each distinct
  // generated topology is separately bound to its next-state/run laws.
  test('ROHD pipelines refine an inductive arbitrary-depth specification',
      () async {
    final checks = LeanChecks();
    for (final (depth, width) in [(1, 1), (3, 65)]) {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanDutModel('InductivePipeline$depth',
          {'clk': 1, 'reset': 1, 'enable': 1, 'data': width}, (i) {
        final pipeline = Pipeline(i['clk']!,
            stages: [for (var stage = 0; stage < depth; stage++) (p) => []],
            signals: [i['data']!],
            reset: i['reset'],
            stalls: List.filled(depth, ~i['enable']!));
        return {'y': pipeline.get(i['data']!)};
      },
          signals: {'clk': clk},
          synthesizer: LeanSynthesizer(genericWidths: true));
      final t = model.topName;
      final elements = model.topDefinition.result.modelStateElements;
      expect(elements, hasLength(depth));
      final fields = [
        for (var stage = 1; stage <= depth; stage++)
          elements.entries
              .singleWhere((e) =>
                  e.value is Logic &&
                  (e.value as Logic).name == 'data_stage${stage}_i')
              .key
      ];
      checks
        ..add(model, '''
def $t.stages {w : Nat} (s : $t.State w) : List (BitVec w) :=
  [${fields.map((f) => 's.$f').join(', ')}]

theorem ${t}_next {w : Nat} (s : $t.State w)
    (clk reset enable : BitVec 1) (data : BitVec w) :
    $t.stages ($t.step s clk reset enable data) =
      Spec.pipelineNext ($t.stages s) data enable reset := by
  ${model.bv1CasesTactic(using: [
              '$t.stages',
              'Spec.pipelineNext',
              'Spec.pipelineShift_eq_take'
            ])}

theorem ${t}_output {w : Nat} (s : $t.State w)
    (clk reset enable : BitVec 1) (data : BitVec w) :
    ($t.out s clk reset enable data).y = ($t.stages s).getLastD data := by rfl

theorem ${t}_run {w : Nat} (s : $t.State w) (inputs : List ($t.In w)) :
    $t.stages ($t.runState s inputs) =
      inputs.foldl (fun qs i =>
        Spec.pipelineNext qs i.data i.enable i.reset) ($t.stages s) := by
  exact Spec.runState_refines $t.stepIn
    (fun qs i => Spec.pipelineNext qs i.data i.enable i.reset)
    $t.stages
    (fun s i => by
      simpa only [$t.stepIn, $t.cycleIn, $t.step] using
        (${t}_next s i.clk i.reset i.enable i.data)) s inputs

/-- Every data stream and every time after the latency, not a bounded trace. -/
theorem ${t}_latency {w : Nat} (s : $t.State w)
    (input : Nat → BitVec w) (time : Nat) :
    ($t.out ($t.runState s ((List.range (time + $depth)).map
      (fun k => ({ clk := 1#1, reset := 0#1, enable := 1#1, data := input k } : $t.In w))))
      1#1 0#1 1#1 (input (time + $depth))).y = input time := by
  rw [${t}_output, ${t}_run]
  have hr : ((List.range (time + $depth)).map
      (fun k => ({ clk := 1#1, reset := 0#1, enable := 1#1, data := input k } : $t.In w))).foldl
      (fun qs i => Spec.pipelineNext qs i.data i.enable i.reset) ($t.stages s) =
      Spec.pipelineAdvance ($t.stages s) input (time + $depth) := by
    simp only [List.foldl_map]
    simpa [Spec.pipelineNext] using
      (Spec.pipelineAdvance_fold ($t.stages s) input (time + $depth)).symm
  rw [hr]
  have hlength : ($t.stages s).length = $depth := by rfl
  simpa only [hlength] using
    Spec.pipelineAdvance_latency ($t.stages s) input time
#kernel_checked ${t}_next
#kernel_checked ${t}_output
#kernel_checked ${t}_run
#kernel_checked ${t}_latency
#kernel_checked Spec.runState_refines
#kernel_checked Spec.pipelineShift_length
#kernel_checked Spec.pipeline_reset
#kernel_checked Spec.pipeline_hold
#kernel_checked Spec.pipelineNext_length
#kernel_checked Spec.pipeline_latency
#kernel_checked Spec.pipelineSignal_shift
#kernel_checked Spec.pipelineAdvance_output
#kernel_checked Spec.pipelineAdvance_latency
#kernel_checked Spec.pipelineRun_length
''', imports: const ['Rohd.Spec.Sequential'])
        ..add(model, await leanRandomCosim(model, clk), suffix: 'Cosim');
      expectSystemVerilogAgrees(model, clk: clk);
      await Simulator.reset();
    }
    await checks.run();
  });
}
