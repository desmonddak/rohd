// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_reset_layouts_test.dart
// Symbolic reset histories for structured and typed-array registers.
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

class _Entry extends LogicStructure {
  final int dataWidth;
  final int tagWidth;
  Logic get data => elements[0];
  Logic get tag => elements[1];

  _Entry(this.dataWidth, this.tagWidth, {String? name})
      : super([
          Logic(name: 'data', width: dataWidth),
          Logic(name: 'tag', width: tagWidth)
        ], name: name ?? 'entry');

  @override
  _Entry clone({String? name}) => _Entry(dataWidth, tagWidth, name: name);
}

typedef _Bank = TypedLogicArray<_Entry, LogicValue>;

Map<Logic, LeanWidthExpr> _widths(_Bank bank) => {
      for (final entry in bank.arrayElements) ...{entry.data: _w, entry.tag: _v}
    };

class _ResetBank extends Module {
  final bool asynchronous;
  final bool activeLow;
  final bool procedural;
  final bool dynamicValue;
  late final _ResetBank? _child;
  late final FlipFlop<_Bank>? _register;
  _Bank get q => output('q') as _Bank;

  _ResetBank(Logic clk, Logic reset, Logic enable, _Bank data, _Bank resetValue,
      {required this.asynchronous,
      required this.activeLow,
      required this.procedural,
      this.dynamicValue = true,
      bool nested = false})
      : super(
            definitionName: 'ResetBank_A${asynchronous}_L${activeLow}_'
                'P${procedural}_D$dynamicValue${nested ? 'Harness' : ''}') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    enable = addInput('enable', enable);
    data = addTypedInput('data', data);
    resetValue = addTypedInput('resetValue', resetValue);
    final q = addTypedOutput('q', data.clone);
    if (nested) {
      _child = _ResetBank(clk, reset, enable, data, resetValue,
          asynchronous: asynchronous,
          activeLow: activeLow,
          procedural: procedural,
          dynamicValue: dynamicValue);
      _register = null;
      q <= _child!.q;
    } else {
      _child = null;
      final resetSignal = activeLow ? ~reset : reset;
      if (procedural) {
        _register = null;
        Sequential.multi(
            [],
            [
              If(enable, then: [q < data])
            ],
            negedgeTriggers: [clk],
            reset: resetSignal,
            asyncReset: asynchronous,
            resetValues: {q: dynamicValue ? resetValue : 0});
      } else {
        _register = FlipFlop<_Bank>(clk, data,
            en: enable,
            reset: resetSignal,
            asyncReset: asynchronous,
            resetValue: dynamicValue ? resetValue : 0);
        q <= _register!.q;
      }
    }
  }

  _ResetBank.atWidths(int w, int v,
      {required bool asynchronous,
      required bool activeLow,
      required bool procedural,
      bool dynamicValue = true,
      bool nested = false})
      : this(
            Logic()..put(0),
            Logic()..put(activeLow ? 1 : 0),
            Logic()..put(0),
            _Bank([2], ({name}) => _Entry(w, v, name: name))..put(0),
            _Bank([2], ({name}) => _Entry(w, v, name: name))..put(0),
            asynchronous: asynchronous,
            activeLow: activeLow,
            procedural: procedural,
            dynamicValue: dynamicValue,
            nested: nested);

  LeanParameterization parameters() =>
      _parametersFor(input('data') as _Bank, input('resetValue') as _Bank, q, {
        if (_child != null) _child: {'W': _w, 'V': _v},
        if (_register != null) _register: {'W': _w, 'V': _v}
      });
}

LeanParameterization _parametersFor(_Bank data, Logic? resetValue, _Bank q,
        Map<Module, Map<String, LeanWidthExpr>> children) =>
    LeanParameterization(values: {
      'W': data.arrayElements.first.dataWidth,
      'V': data.arrayElements.first.tagWidth
    }, widths: {
      ..._widths(data),
      if (resetValue is _Bank) ..._widths(resetValue),
      ..._widths(q)
    }, children: children);

LeanParameterization? _parameters(Module module) {
  if (module is _ResetBank) {
    return module.parameters();
  }
  if (module is FlipFlop<_Bank>) {
    return _parametersFor(module.input('d') as _Bank,
        module.tryInput('resetValue'), module.q, {});
  }
  return null;
}

String _binding(LeanModel model) {
  final t = model.topName;
  final top = model.top as _ResetBank;
  final dut = top._child ?? top;
  var path = '';
  if (top._child != null) {
    final childField = model.topDefinition.result.modelStateElements.entries
        .singleWhere((e) => identical(e.value, dut))
        .key;
    path = '$childField.';
  }
  final dutDefinition =
      model.definitions.singleWhere((d) => identical(d.result.module, dut));
  final register = dut._register;
  final stateDefinition = register == null
      ? dutDefinition
      : model.definitions
          .singleWhere((d) => identical(d.result.module, register));
  if (register != null) {
    final registerField = dutDefinition.result.modelStateElements.entries
        .singleWhere((e) => identical(e.value, register))
        .key;
    path += '$registerField.';
  }
  final bank = register?.q ?? dut.q;
  final spec = dut.asynchronous ? 'Spec.FourAsync' : 'Spec.FourEvent';
  final rising = !dut.procedural;
  final reset = dut.activeLow ? '(LV.not i.reset)' : 'i.reset';
  final history = register == null && dut.activeLow
      ? 'previous_reset_inverted'
      : 'previous_reset';
  final unfold = model.unfoldNames
      .where((name) => !name.startsWith('Rohd.LV.'))
      .join(', ');
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final buf = StringBuffer('''
theorem ${t}_region {W V : Nat} : $t.Valid W V ↔ 0 < W ∧ 0 < V := by
  simp only [$regions] <;> omega
#kernel_checked ${t}_region
''');
  for (final (index, entry) in bank.arrayElements.indexed) {
    for (final (label, leaf, width, offset) in [
      ('data', entry.data, 'W', '$index * (W + V)'),
      ('tag', entry.tag, 'V', '$index * (W + V) + W')
    ]) {
      final state = stateDefinition.result.modelStateElements.entries
          .singleWhere((e) =>
              identical(e.value, leaf) ||
              identical(e.value, leaf.srcConnection))
          .key;
      final name = '${label}_$index';
      final rv = dut.dynamicValue
          ? '(LV.extract ($offset) $width i.resetValue)'
          : '(LV.ofBV 0#$width)';
      buf.writeln('''
def $t.${name}Input {W V : Nat} (i : $t.In W V) : $spec.Input $width :=
  ⟨i.clk, ⟨LV.extract ($offset) $width i.data, i.enable, $reset, $rv⟩⟩

def $t.${name}State {W V : Nat} (s : $t.State W V) : $spec.State $width :=
  ⟨s.${path}previous_clk, ${dut.asynchronous ? 's.$path$history, ' : ''}s.$path$state⟩

theorem ${t}_${name}_event {W V : Nat} (s : $t.State W V) (i : $t.In W V) :
    $t.${name}State ($t.stepIn s i) =
      $spec.rtlNext $rising ($t.${name}State s) ($t.${name}Input i) := by
  simp (disch := omega) [$t.${name}State, $t.${name}Input, $t.stepIn, $t.cycleIn,
    $unfold, $spec.rtlNext, ${dut.asynchronous ? '$spec.triggered, ' : ''}
    Spec.FourRegister.rtlNext, Spec.FourRegister.tree, Spec.IfTree.rtl,
    LV.cast, LV.extract, LV.append,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb',
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_add, or_comm]

theorem ${t}_${name}_run {W V : Nat} (s : $t.State W V) (events : List ($t.In W V)) :
    $t.${name}State ($t.runState s events) =
      events.foldl (fun state i => $spec.rtlNext $rising state
        ($t.${name}Input i)) ($t.${name}State s) := by
  exact Spec.runState_refines $t.stepIn
    (fun state i => $spec.rtlNext $rising state ($t.${name}Input i))
    $t.${name}State ${t}_${name}_event s events
#kernel_checked ${t}_${name}_event
#kernel_checked ${t}_${name}_run
''');
    }
  }
  return buf.toString();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Every leaf has its own symbolic width; array order and typed reset
  // structure must survive both hierarchy levels and both lowering paths.
  test('typed reset layouts bind symbolic widths and complete event histories',
      () async {
    final checks = LeanChecks();
    for (final (asynchronous, activeLow, procedural, nested, dynamicValue) in [
      for (final asynchronous in [false, true])
        for (final activeLow in [false, true])
          for (final procedural in [false, true])
            for (final nested in [false, true])
              (asynchronous, activeLow, procedural, nested, true),
      for (final procedural in [false, true])
        (true, true, procedural, true, false)
    ]) {
      final model = await leanModelOf(
          _ResetBank.atWidths(3, 2,
              asynchronous: asynchronous,
              activeLow: activeLow,
              procedural: procedural,
              nested: nested,
              dynamicValue: dynamicValue),
          synthesizer: LeanSynthesizer(
              eventDriven: true,
              fourState: true,
              parameterization: _parameters));
      checks.add(model, _binding(model),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Change one field's reset value without an edge while reset is asserted.
  // The packed trace includes heterogeneous, mixed X/Z leaves without repair.
  test('typed reset layouts replay synchronous and asynchronous X/Z payloads',
      () async {
    final checks = LeanChecks();
    for (final (w, v, fourState) in [
      (8, 3, false),
      for (final (w, v) in [(1, 2), (8, 3), (65, 2)]) (w, v, true)
    ]) {
      for (final asynchronous in [false, true]) {
        for (final procedural in [false, true]) {
          final dut = _ResetBank.atWidths(w, v,
              asynchronous: asynchronous,
              activeLow: true,
              procedural: procedural,
              nested: true);
          final model = await leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  eventDriven: true,
                  fourState: fourState,
                  parameterization: _parameters));
          final width = 2 * (w + v);
          final zero = LogicValue.ofInt(0, width);
          final mixed = [
            LogicValue.filled(v, fourState ? LogicValue.z : LogicValue.zero),
            LogicValue.filled(w, LogicValue.one),
            LogicValue.filled(v, fourState ? LogicValue.x : LogicValue.one),
            LogicValue.filled(w, fourState ? LogicValue.z : LogicValue.zero)
          ].rconcat();
          final events = <Map<String, LogicValue>>[];
          var current = {
            'clk': LogicValue.zero,
            'reset': LogicValue.one,
            'enable': LogicValue.zero,
            'data': zero,
            'resetValue': zero
          };
          void event(Map<String, LogicValue> change) {
            current = {...current, ...change};
            events.add(current);
          }

          event({});
          event({'reset': LogicValue.zero});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'resetValue': mixed});
          final held = events.length - 1;
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'resetValue': zero});
          final heldAgain = events.length - 1;
          event({'reset': LogicValue.one});
          event({'enable': LogicValue.one, 'data': mixed});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          if (fourState) {
            event({'reset': LogicValue.x});
            event({'clk': LogicValue.one});
            event({'clk': LogicValue.zero});
          }
          event({'reset': LogicValue.one});
          event({'reset': LogicValue.zero});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          final rtl = systemVerilogFourState(dut, events);
          if (rtl == null) {
            markTestSkipped('Icarus Verilog (iverilog) not found.');
            return;
          }
          final rohd = await rohdEventTrace(dut, events);
          expect(rtl[held]['q'], zero);
          expect(rohd[held]['q'], zero);
          expect(rtl[heldAgain]['q'], mixed);
          expect(rohd[heldAgain]['q'], mixed);
          expect(rtl.last['q'], zero);
          expect(rohd.last['q'], zero);
          final guards = StringBuffer();
          String literal(LogicValue value) =>
              LeanSynthesizer.fourStateLiteral(value);
          var prior = LogicValue.filled(width, LogicValue.z);
          var previousClock = LogicValue.zero;
          var previousReset = LogicValue.zero;
          for (final (j, input) in events.indexed) {
            model.addVector(input, rtl[j]);
            final clock = input['clk']!;
            final reset = ~input['reset']!;
            final sample = '⟨${literal(clock)}, ⟨${literal(input['data']!)},'
                ' ${literal(input['enable']!)}, ${literal(reset)},'
                ' ${literal(input['resetValue']!)}⟩⟩';
            final spec = asynchronous ? 'Spec.FourAsync' : 'Spec.FourEvent';
            guards.writeln('#guard ($spec.rohdNext ${!procedural}'
                ' ⟨${literal(previousClock)},'
                ' ${asynchronous ? '${literal(previousReset)}, ' : ''}'
                '${literal(prior)}⟩ $sample).value ='
                ' ${literal(rohd[j]['q']!)}');
            prior = rohd[j]['q']!;
            previousClock = clock;
            previousReset = reset;
          }
          checks.add(
              model,
              '${fourState ? _binding(model) : ''}\n'
              '${model.vectorGuards()}\n$guards',
              imports: const ['Rohd.Spec.FourStateRegions']);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });
}
