// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_examples_test.dart
// Proves repository examples using child lemmas and checked contracts.
//
// 2026 December 1
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 15))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/examples/filter_bank/coeff_bank.dart';
import 'package:rohd/src/examples/filter_bank/filter_bank.dart';
import 'package:rohd/src/examples/filter_bank/filter_channel.dart';
import 'package:rohd/src/examples/filter_bank/filter_controller.dart';
import 'package:rohd/src/examples/filter_bank/filter_sample.dart';
import 'package:rohd/src/examples/filter_bank/mac_unit.dart';
import 'package:rohd/src/examples/filter_bank/shared_data_bus.dart';
import 'package:rohd/src/examples/oven_fsm_modules.dart';
import 'package:rohd/src/examples/tree_modules.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

Future<LeanModel> _model(Module module, String name,
    {bool generic = true}) async {
  await module.build();
  return LeanModel(module,
      name: name,
      synthesizer: LeanSynthesizer(genericWidths: generic, plainLocals: true));
}

String _treeProofs(LeanModel model) {
  final body = StringBuffer();
  for (final definition in model.definitions) {
    final inputs = definition.result.module.inputs.keys.toList();
    body.writeln('''
theorem ${definition.name}_sum {w : Nat} (${inputs.join(' ')} : BitVec w) :
    (${definition.name} ${inputs.join(' ')}).out = ${inputs.join(' + ')} := by
  simp only [${[
      definition.name,
      for (final child in definition.children) '${child}_sum',
      'BitVec.add_assoc'
    ].join(', ')}]
#kernel_checked ${definition.name}_sum
''');
  }
  return body.toString();
}

String _macProofs(LeanModel model) {
  final t = model.topName;
  final unfold = model.unfoldNames.join(', ');
  return '''
/-- Two enabled edges produce the product plus the aligned accumulator. -/
theorem ${t}_latency {w : Nat} (s : $t.State w)
    (a b acc a1 b1 acc1 : BitVec w) (c0 c1 : BitVec 1) :
    ($t.moore ($t.step ($t.step s a b acc c0 0#1 1#1)
      a1 b1 acc1 c1 0#1 1#1)).result = a * b + acc := by
  simp [$unfold]

theorem ${t}_hold {w : Nat} (s : $t.State w)
    (a b acc : BitVec w) (clk : BitVec 1) :
    $t.step s a b acc clk 0#1 0#1 = s := by
  cases s
  simp [$unfold]

theorem ${t}_reset {w : Nat} (s : $t.State w)
    (a b acc : BitVec w) (clk enable : BitVec 1) :
    $t.step s a b acc clk 1#1 enable = $t.init := by
  simp [$unfold, $t.init]
#kernel_checked ${t}_latency
#kernel_checked ${t}_hold
#kernel_checked ${t}_reset
''';
}

String _counterProofs(LeanModel model) {
  final t = model.topName;
  return '''
theorem ${t}_next (s : $t.State) (enable reset clk : BitVec 1) :
    ($t.step s enable reset clk).val = Spec.counterNext s.val enable reset := by
  rfl

/-- Refinement holds on arbitrary runs, not merely a bounded trace. -/
theorem ${t}_run (s : $t.State) (inputs : List $t.In) :
    ($t.runState s inputs).val =
      Spec.counterRun s.val (inputs.map (fun i => (i.en, i.reset))) := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simpa [$t.runState, Spec.counterRun, $t.stepIn, $t.cycleIn, $t.cycle,
      Spec.counterNext, Spec.registerNext] using ih ($t.stepIn s i)
#kernel_checked ${t}_next
#kernel_checked ${t}_run
''';
}

/// A state representation different from the example's flop implementation.
class _CounterReference extends Module {
  _CounterReference(int width)
      : super(definitionName: 'ExampleCounterReference_W$width') {
    final enable = addInput('en', Logic());
    final reset = addInput('reset', Logic());
    final clk = addInput('clk', Logic());
    final count = Logic(name: 'count', width: width);
    Sequential(clk, reset: reset, [
      If(enable, then: [count < count + 1]),
    ]);
    addOutput('val', width: width) <= count;
  }
}

LeanContract _counterContract({bool wrong = false}) =>
    LeanContract.reference('Counter',
        appliesTo: (module) => module is Counter,
        reference: (module) => _CounterReference(module.output('val').width),
        stateMap: (_) => '{ count := s.val${wrong ? ' + 1#8' : ''} }');

Future<LeanChecks> _ovenChecks({bool wrong = false}) async {
  final hardware = await _model(
      OvenModule(Logic(width: 2), Logic(), Logic()), 'ExampleOven',
      generic: false);
  final model = await hardware.abstracted([_counterContract(wrong: wrong)]);
  expect(model.opened, hasLength(1));
  final t = model.topName;
  final counter =
      model.topDefinition.result.instanceNames[model.opened.single.module]!;
  return LeanChecks()
    ..add(
        model,
        '''
theorem ${t}_reset (s : $t.State) (button : BitVec 2) (clk : BitVec 1) :
    ($t.step s button 1#1 clk).currentState = 0#2 := by
  ${model.bvDecideTactic()}

theorem ${t}_paused (s : $t.State) (button : BitVec 2)
    (reset clk : BitVec 1) (h : s.currentState = 2#2) :
    ($t.step s button reset clk).$counter.count = s.$counter.count := by
  ${model.bvDecideTactic()}

/-- Pause has priority over simultaneous timer expiry. -/
theorem ${t}_pause_priority (s : $t.State) (clk : BitVec 1)
    (h : s.currentState = 1#2) (expired : s.$counter.count = 4#8) :
    ($t.step s 1#2 0#1 clk).currentState = 2#2 := by
  ${model.bvDecideTactic()}

theorem ${t}_completes (s : $t.State) (clk : BitVec 1)
    (h : s.currentState = 1#2) (expired : s.$counter.count = 4#8) :
    ($t.step s 3#2 0#1 clk).currentState = 3#2 := by
  ${model.bvDecideTactic()}
''',
        suffix: 'Claims')
    ..addContractChecks(model);
}

/// Local child laws are proved once per definition. The parent proof below
/// opens only the top's wiring and these laws, never the child datapaths.
String _bankProofs(LeanModel model, int width, int channels) {
  final body = StringBuffer();
  for (final definition in model.definitions) {
    final module = definition.result.module;
    final t = definition.name;
    if (module is FilterChannel) {
      body.writeln('''
theorem ${t}_reset_valid (s : $t.State) (data : BitVec $width)
    (valid clk enable : BitVec 1) :
    ($t.cycle s data valid clk 1#1 enable).next.validPipe = 0#1 := by rfl

theorem ${t}_reset_data (s : $t.State) (data : BitVec $width)
    (valid clk enable : BitVec 1) :
    ($t.cycle s data valid clk 1#1 enable).next.outputReg = 0#$width := by rfl

theorem ${t}_zero (s : $t.State) (h : s.outputReg = 0#$width) :
    ($t.moore s).dataOut = 0#$width := by
  simp [$t.moore, h]

theorem ${t}_valid (s : $t.State) :
    ($t.moore s).validOut = s.validPipe := by rfl
#kernel_checked ${t}_reset_valid
#kernel_checked ${t}_reset_data
#kernel_checked ${t}_zero
#kernel_checked ${t}_valid
''');
    } else if (module is FilterController) {
      body.writeln('''
theorem ${t}_reset (s : $t.State) (clk start valid done : BitVec 1) :
    ($t.cycle s clk 1#1 start valid done).next.currentState = 0#3 := by rfl

theorem ${t}_idle (s : $t.State) (h : s.currentState = 0#3) :
    ($t.moore s).state = 0#3 ∧ ($t.moore s).doneFlag = 0#1 := by
  simp [$t.moore, h]
#kernel_checked ${t}_reset
#kernel_checked ${t}_idle
''');
    }
  }
  final t = model.topName;
  final inputs =
      List.generate(channels, (i) => '(sample$i : BitVec ${width + 1})');
  final args = List.generate(channels, (i) => 'sample$i').join(' ');
  final rules = <String>[
    '$t.step',
    '$t.cycle',
    '$t.moore',
    for (final d in model.definitions)
      if (d.result.module is FilterChannel) ...[
        '${d.name}_reset_valid',
        '${d.name}_reset_data',
        '${d.name}_zero',
        '${d.name}_valid',
      ] else if (d.result.module is FilterController) ...[
        '${d.name}_reset',
        '${d.name}_idle',
      ]
  ];
  body.writeln('''
theorem ${t}_reset (s : $t.State) (clk start done : BitVec 1)
    ${inputs.join(' ')} :
    let next := $t.step s clk 1#1 start done $args
    ($t.moore next).channelOut = 0#${width * channels} ∧
    ($t.moore next).validOut = 0#1 ∧
    ($t.moore next).done = 0#1 ∧
    ($t.moore next).state = 0#3 := by
  dsimp only
  simp only [${rules.join(', ')}]
  simp
#kernel_checked ${t}_reset
''');
  return body.toString();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Every parent uses already proved child sums; no child implementation
  // appears in that parent's simplification rules.
  test('reduction trees compose child proofs at every payload width', () async {
    final checks = LeanChecks();
    for (final leaves in [1, 2, 3, 5, 16, 33]) {
      final model = await _model(
          TreeOfTwoInputModules(
              List.generate(leaves, (_) => Logic(width: 8)), (a, b) => a + b),
          'ExampleTree_N$leaves');
      checks.add(model, _treeProofs(model));
      await Simulator.reset();
    }
    await checks.run();
  });

  // This is the actual example MAC, including both pipeline stalls.
  test('MAC latency, reset and hold are independent of data width', () async {
    final hashes = <String>{};
    final checks = LeanChecks();
    for (final width in [1, 2, 8, 65, 200]) {
      final clk = SimpleClockGenerator(10).clk;
      final model = await _model(
          MacUnit(Logic(width: width), Logic(width: width), Logic(width: width),
              clk, Logic(), Logic(),
              dataWidth: width),
          'ExampleMac');
      hashes.add(model.topDefinition.contentHash);
      checks
        ..add(model, _macProofs(model))
        ..add(model, await leanRandomCosim(model, clk, cycles: 24),
            suffix: 'Cosim_W$width');
      if (width == 8) {
        expectSystemVerilogAgrees(model, clk: clk);
      }
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  // The binding is width-specific; the reference transition and run laws
  // are general, and the refinement covers arbitrary input-list lengths.
  test('example counters refine the general specification on arbitrary runs',
      () async {
    final checks = LeanChecks();
    for (final width in [1, 2, 8, 65, 200]) {
      final model = await _model(
          Counter(Logic(), Logic(), Logic(), width: width),
          'ExampleCounter_W$width');
      checks.add(model, _counterProofs(model),
          imports: const ['Rohd.Spec.Sequential']);
    }
    await checks.run();
  });

  test('the oven FSM is proved from its checked counter contract', () async {
    await (await _ovenChecks()).run();
  });

  // A true parent claim cannot certify a child with the wrong state relation.
  test('oven composition rejects an incorrect child state binding', () async {
    final outcomes = await (await _ovenChecks(wrong: true)).each();
    expect(
        outcomes.where((o) => o.name.endsWith('Claims')).single.passed, isTrue);
    expect(
        outcomes.where((o) => o.name.contains('Meets_Counter')).single.passed,
        isFalse);
  });

  // Every address is checked, while coefficient bits remain universally
  // quantified. This binds each array layout without enumerating its data.
  test('coefficient banks select every address of their packed input array',
      () async {
    final checks = LeanChecks();
    for (final (taps, width) in [(1, 1), (2, 4), (3, 8), (5, 65)]) {
      final indexWidth = taps == 1 ? 1 : (taps - 1).bitLength;
      final model = await _model(
          CoeffBank(Logic(width: indexWidth), LogicArray([taps], width),
              numTaps: taps, dataWidth: width),
          'ExampleCoeff_T${taps}_W$width',
          generic: false);
      final t = model.topName;
      final body = StringBuffer();
      for (var index = 0; index < 1 << indexWidth; index++) {
        final expected = index < taps
            ? "BitVec.extractLsb' ${index * width} $width coefficients"
            : '0#$width';
        body.writeln('''
theorem ${t}_address$index (coefficients : BitVec ${taps * width}) :
    ($t $index#$indexWidth coefficients).coeffOut = $expected := by
  simp [${model.unfoldNames.join(', ')}]
#kernel_checked ${t}_address$index
''');
      }
      checks.add(model, body.toString());
      await Simulator.reset();
    }
    await checks.run();
  });

  // The inductive invariant extends the one-edge checks to any run length.
  test('filter controllers preserve legal states on arbitrary runs', () async {
    final checks = LeanChecks();
    for (final drain in [0, 1, 5, 255]) {
      final model = await _model(
          FilterController(Logic(), Logic(), Logic(), Logic(), Logic(),
              drainCycles: drain),
          'ExampleController_D$drain');
      final t = model.topName;
      checks.add(model, '''
def ${t}_Legal (s : $t.State) : Prop := BitVec.ule s.currentState 4#3 = true

theorem ${t}_preserves (s : $t.State) (i : $t.In) (h : ${t}_Legal s) :
    ${t}_Legal ($t.stepIn s i) := by
  simp only [${t}_Legal, $t.stepIn, $t.cycleIn, $t.cycle] at *
  bv_decide

theorem ${t}_legal_reset (s : $t.State) (clk start valid done : BitVec 1) :
    ${t}_Legal ($t.step s clk 1#1 start valid done) := by
  simp [${t}_Legal, ${model.unfoldNames.join(', ')}]

theorem ${t}_always_legal (s : $t.State) (clk start valid done : BitVec 1)
    (inputs : List $t.In) :
    ${t}_Legal ($t.runState ($t.step s clk 1#1 start valid done) inputs) :=
  runState_invariant $t.stepIn ${t}_Legal ${t}_preserves inputs _
    (${t}_legal_reset s clk start valid done)

theorem ${t}_expires (s : $t.State) (clk start valid done : BitVec 1)
    (h : s.currentState = 3#3) (elapsed : s.drainCount = $drain#8) :
    ($t.step s clk 0#1 start valid done).currentState = 4#3 := by
  simp [${model.unfoldNames.join(', ')}, h, elapsed]

theorem ${t}_done (s : $t.State) (h : s.currentState = 4#3) :
    ($t.moore s).doneFlag = 1#1 ∧ ($t.moore s).filterEnable = 0#1 := by
  simp [${model.unfoldNames.join(', ')}, h]
#kernel_checked ${t}_legal_reset
#kernel_checked ${t}_expires
#kernel_checked ${t}_done
''');
      await Simulator.reset();
    }
    await checks.run();
  });

  // Composing reset laws avoids bit-blasting the multiply-accumulate
  // datapaths or the product of all channel states.
  test('filter-bank reset is proved by composing channel and controller laws',
      () async {
    final checks = LeanChecks();
    for (final (taps, width, channels) in [(1, 1, 1), (2, 4, 2), (3, 8, 2)]) {
      final model = await _model(
          FilterBank(
              Logic(),
              Logic(),
              Logic(),
              List.generate(channels, (_) => FilterSample(dataWidth: width)),
              Logic(),
              numTaps: taps,
              dataWidth: width,
              numChannels: channels,
              coefficients: [
                for (var ch = 0; ch < channels; ch++)
                  List.generate(taps, (i) => (ch + i + 1) % (1 << width))
              ]),
          'ExampleBank_T${taps}_W${width}_C$channels');
      checks.add(model, _bankProofs(model, width, channels));
      expect(model.top.dumpSystemVerilog(), contains('module'));
      await Simulator.reset();
    }
    await checks.run();
  });

  // Bidirectional resolution is an explicit unsupported boundary, not a
  // property inferred from the unidirectional filter-bank proofs.
  test('the shared bidirectional bus remains an explicit proof gap', () async {
    final bus = SharedDataBus(LogicNet(width: 4), Logic(), Logic(), Logic(),
        dataWidth: 4);
    await bus.build();
    expect(() => LeanModel(bus), throwsA(isA<LeanSynthesisException>()));
  });
}
