// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_structures_test.dart
// Co-simulation and proofs for the Lean models of ROHD's fundamental
// structures: conditional blocks, flip-flops, state machines, pipelines,
// structured signals, and hierarchy.
//
// 2026 November 24
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Lean checks take minutes when nothing has been checked before.
@TestOn('vm')
@Timeout(Duration(minutes: 20))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

enum LeanTestFsmState { idle, busy, done }

/// A structure with two fields of different widths.
class _Pair extends LogicStructure {
  final Logic lo;
  final Logic hi;

  _Pair({String? name})
      : this._(Logic(name: 'lo', width: 2), Logic(name: 'hi', width: 3),
            name: name);

  _Pair._(this.lo, this.hi, {String? name})
      : super([lo, hi], name: name ?? 'pair');

  @override
  _Pair clone({String? name}) => _Pair(name: name);
}

/// Structured and array ports.
class _StructuredPorts extends Module {
  _StructuredPorts(_Pair p, LogicArray items, Logic sel)
      : super(definitionName: 'LeanStruct_Ports') {
    p = addTypedInput('p', p);
    items = addInputArray('items', items, dimensions: [3]);
    sel = addInput('sel', sel);
    final q = addTypedOutput('q', p.clone);
    q.lo <= mux(sel, p.lo, ~p.lo);
    q.hi <= p.hi + 1;
    addOutput('flat', width: 5) <= p;
    addOutput('middle') <= items.elements[1];
    final swapped = addOutputArray('swapped', dimensions: [3]);
    swapped.elements[0] <= items.elements[2];
    swapped.elements[1] <= items.elements[1];
    swapped.elements[2] <= items.elements[0];
  }
}

/// A port that is an array of structures.
class _TypedArrayPorts extends Module {
  _TypedArrayPorts(TypedLogicArray<_Pair, LogicValue> entries, Logic sel)
      : super(definitionName: 'LeanStruct_TypedArray') {
    entries = addTypedInput('entries', entries);
    sel = addInput('sel', sel);
    addTypedOutput('chosen', entries.at([0]).clone) <=
        mux<_Pair>(sel, entries.at([1]), entries.at([0]));
    addOutput('los', width: 4) <=
        [
          entries.at([1]).lo,
          entries.at([0]).lo
        ].concat();
    addTypedOutput('copied', entries.clone) <= entries;
  }
}

/// A structure held in a typed flip-flop, selected by a typed multiplexer,
/// and assigned as a whole inside a conditional block.
class _StructuredState extends Module {
  _StructuredState(Logic clk, Logic reset, Logic sel, _Pair p)
      : super(definitionName: 'LeanStruct_State') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    sel = addInput('sel', sel);
    p = addTypedInput('p', p);
    final registered = flop(clk, p, reset: reset);
    final assigned = p.clone(name: 'assigned');
    Sequential(
        clk,
        [
          If(sel, then: [assigned < p], orElse: [assigned < registered]),
        ],
        reset: reset);
    addTypedOutput('registered', p.clone) <= registered;
    addTypedOutput('chosen', p.clone) <= mux<_Pair>(sel, p, registered);
    addTypedOutput('assigned', p.clone) <= assigned;
    addTypedOutput('passed', p.clone) <= Passthrough<_Pair>(p).out;
  }
}

/// A module whose ports come from an interface.
class _InterfaceDut extends Module {
  _InterfaceDut(PairInterface interface)
      : super(definitionName: 'LeanStruct_Interface') {
    final ports = addPairInterfacePorts(interface, PairRole.consumer);
    ports.port('ready') <= ~ports.port('valid') | ports.port('data').or();
    addOutput('echo', width: 3) <= ports.port('data');
  }
}

/// A register with a Moore output (`q`) and a Mealy output (`same`).
class _Stage extends Module {
  Logic get q => output('q');
  Logic get same => output('same');

  _Stage(Logic clk, Logic reset, Logic en, Logic d, {required super.name})
      : super(definitionName: 'LeanHier_Stage') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    en = addInput('en', en);
    d = addInput('d', d, width: d.width);
    addOutput('q', width: d.width) <= flop(clk, d, en: en, reset: reset);
    addOutput('same') <= d.eq(q);
  }
}

/// A combinational leaf used more than once.
class _Incrementer extends Module {
  Logic get y => output('y');

  _Incrementer(Logic a)
      : super(definitionName: 'LeanHier_Incrementer', name: 'incrementer') {
    a = addInput('a', a, width: a.width);
    addOutput('y', width: a.width) <= a + 1;
  }
}

/// Two chained stages; the second is enabled only when the first's Mealy
/// output reports a change, so the parent consumes both kinds of output.
class _Chain extends Module {
  _Chain(Logic clk, Logic reset, Logic d)
      : super(definitionName: 'LeanHier_Chain') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    d = addInput('d', d, width: d.width);
    final first =
        _Stage(clk, reset, Const(1), _Incrementer(d).y, name: 'first');
    final second = _Stage(clk, reset, ~first.same, _Incrementer(first.q).y,
        name: 'second');
    addOutput('q', width: d.width) <= second.q;
    addOutput('settled') <= first.same & second.same;
  }
}

/// A leaf whose behavior exists only as SystemVerilog text.
/// A child whose only output its parent does not use.
class _Unused extends Module {
  _Unused(Logic a) : super(name: 'unused', definitionName: 'LeanTestUnused') {
    a = addInput('a', a, width: a.width);
    addOutput('y', width: a.width) <= ~a;
  }
}

/// A module with a child that contributes nothing to its outputs.
class _UnusedChild extends Module {
  _UnusedChild(Logic a)
      : super(name: 'unused_child', definitionName: 'LeanTestUnusedChild') {
    a = addInput('a', a, width: a.width);
    _Unused(a);
    addOutput('y', width: a.width) <= _Incrementer(a).y;
  }
}

/// A module with more outputs than a structure may have and keep its
/// extensionality lemma: every bit of the input, separately.
class _ManyOutputs extends Module {
  _ManyOutputs(Logic a)
      : super(
            name: 'many_outputs',
            definitionName: 'LeanTestManyOutputs_W${a.width}') {
    a = addInput('a', a, width: a.width);
    for (var bit = 0; bit < a.width; bit++) {
      addOutput('y$bit') <= a[bit];
    }
  }
}

class _OpaqueLeaf extends Module with SystemVerilog {
  _OpaqueLeaf(Logic a) : super(definitionName: 'LeanUnsupported_Opaque') {
    addInput('a', a);
    addOutput('y');
  }

  @override
  String instantiationVerilog(String instanceType, String instanceName,
          Map<String, String> ports) =>
      '';
}

void main() {
  tearDownAll(closeLeanSession);

  var declared = 0;
  var ran = 0;

  /// Declares a test that counts toward the construct coverage check.
  void structureTest(String name, Future<void> Function() body) {
    declared++;
    test(name, () async {
      await body();
      ran++;
    }, timeout: const Timeout.factor(4));
  }

  tearDown(() async {
    await Simulator.reset();
  });

  group('Combinational', () {
    structureTest('If chains, nesting, and assignment order', () async {
      final model =
          await leanDutModel('LeanComb_If', {'sel': 2, 'a': 3, 'b': 3}, (i) {
        final sel = i['sel']!;
        final a = i['a']!;
        final b = i['b']!;
        final y = Logic(name: 'y', width: 3);
        final z = Logic(name: 'z', width: 3);
        Combinational([
          If.block([
            Iff(sel.eq(0), [y < a]),
            ElseIf(sel.eq(1), [y < b]),
            ElseIf(sel.eq(2), [y < a & b]),
            Else([y < ~a]),
          ]),
          // A later assignment overrides an earlier one.
          z < 0,
          If(a[0], then: [
            z < b,
            If(b[0], then: [z < a + b]),
          ]),
        ]);
        return {'y': y, 'z': z};
      });
      final t = model.topName;
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_y (sel : BitVec 2) (a b : BitVec 3) :
    ($t sel a b).y = if sel = 0#2 then a else if sel = 1#2 then b
      else if sel = 2#2 then a &&& b else ~~~a := by
  ${model.bvDecideTactic()}

theorem ${t}_z (sel : BitVec 2) (a b : BitVec 3) :
    ($t sel a b).z = if a.getLsbD 0 then (if b.getLsbD 0 then a + b else b)
      else 0#3 := by
  ${model.bvDecideTactic()}
''');
      expectSystemVerilogAgrees(model);
    });

    structureTest('Case, CaseZ, and conditional groups', () async {
      final model =
          await leanDutModel('LeanComb_Case', {'sel': 3, 'a': 2, 'b': 2}, (i) {
        final sel = i['sel']!;
        final a = i['a']!;
        final b = i['b']!;
        final y = Logic(name: 'y', width: 2);
        final z = Logic(name: 'z', width: 2);
        final both = Logic(name: 'both', width: 2);
        Combinational([
          Case(sel, [
            CaseItem(Const(0, width: 3), [y < a]),
            CaseItem(Const(5, width: 3), [y < b]),
          ], defaultItem: [
            y < a ^ b
          ]),
          CaseZ(sel, [
            CaseItem(Const(LogicValue.ofString('1zz')), [z < a]),
            CaseItem(Const(LogicValue.ofString('01z')), [z < b]),
          ], defaultItem: [
            z < 0
          ]),
          ConditionalGroup([both < a, both < both.width]),
        ]);
        return {
          'y': y,
          'z': z,
          'both': both,
          'chosen': cases(sel, {1: a, 2: b}, defaultValue: a & b),
        };
      });
      final t = model.topName;
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_y (sel : BitVec 3) (a b : BitVec 2) :
    ($t sel a b).y = if sel = 0#3 then a else if sel = 5#3 then b
      else a ^^^ b := by
  ${model.bvDecideTactic()}

theorem ${t}_z (sel : BitVec 3) (a b : BitVec 2) :
    ($t sel a b).z = if sel.getLsbD 2 then a
      else if sel.getLsbD 1 then b else 0#2 := by
  ${model.bvDecideTactic()}

/-- Within a group, as anywhere in a block, the last assignment wins. -/
theorem ${t}_both (sel : BitVec 3) (a b : BitVec 2) :
    ($t sel a b).both = 2#2 := by
  ${model.bvDecideTactic()}

theorem ${t}_chosen (sel : BitVec 3) (a b : BitVec 2) :
    ($t sel a b).chosen = if sel = 1#3 then a else if sel = 2#3 then b
      else a &&& b := by
  ${model.bvDecideTactic()}
''');
      expectSystemVerilogAgrees(model);
    });

    structureTest('unique and priority cases', () async {
      final model = await leanDutModel(
          'LeanComb_CaseTypes', {'sel': 2, 'a': 2, 'b': 2}, (i) {
        final sel = i['sel']!;
        final a = i['a']!;
        final b = i['b']!;
        final u = Logic(name: 'u', width: 2);
        final p = Logic(name: 'p', width: 2);
        Combinational([
          Case(
              sel,
              [
                CaseItem(Const(0, width: 2), [u < a]),
                CaseItem(Const(1, width: 2), [u < b]),
              ],
              defaultItem: [u < 3],
              conditionalType: ConditionalType.unique),
          Case(
              sel,
              [
                CaseItem(Const(2, width: 2), [p < a]),
                CaseItem(Const(3, width: 2), [p < b]),
              ],
              defaultItem: [p < 0],
              conditionalType: ConditionalType.priority),
        ]);
        return {'u': u, 'p': p};
      });
      final t = model.topName;
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_u (sel a b : BitVec 2) :
    ($t sel a b).u = if sel = 0#2 then a else if sel = 1#2 then b
      else 3#2 := by
  ${model.bvDecideTactic()}

theorem ${t}_p (sel a b : BitVec 2) :
    ($t sel a b).p = if sel = 2#2 then a else if sel = 3#2 then b
      else 0#2 := by
  ${model.bvDecideTactic()}
''');
      expect(
          model.vectors.every((v) => v.outputs.values.every((o) => o.isValid)),
          isTrue);
      expectSystemVerilogAgrees(model);
    });

    structureTest('ROHD leaves a violated unique or priority case undefined',
        () async {
      // A `unique` case in which two items match, or a `unique` or
      // `priority` case in which none does and there is no default, is X in
      // ROHD. The model takes the first matching item, as a SystemVerilog
      // simulation does, and is compared wherever ROHD is defined.
      final model = await leanDutModel(
          'LeanComb_CaseViolations', {'sel': 2, 'k': 2}, (i) {
        final sel = i['sel']!;
        final u = Logic(name: 'u', width: 2);
        final p = Logic(name: 'p', width: 2);
        Combinational([
          Case(
              sel,
              [
                CaseItem(i['k']!, [u < 1]),
                CaseItem(Const(1, width: 2), [u < 2]),
              ],
              conditionalType: ConditionalType.unique),
          Case(
              sel,
              [
                CaseItem(Const(0, width: 2), [p < 1]),
                CaseItem(Const(1, width: 2), [p < 2]),
              ],
              conditionalType: ConditionalType.priority),
        ]);
        return {'u': u, 'p': p};
      });
      final t = model.topName;
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_first_match (sel k : BitVec 2) :
    ($t sel k).u = if sel = k then 1#2 else if sel = 1#2 then 2#2
      else 0#2 := by
  ${model.bvDecideTactic()}
''');
      for (final vector in model.vectors) {
        final sel = vector.inputs['sel']!.toInt();
        final k = vector.inputs['k']!.toInt();
        final matches = (sel == k ? 1 : 0) + (sel == 1 ? 1 : 0);
        expect(vector.outputs['u']!.isValid, matches == 1,
            reason: 'unique case with sel=$sel k=$k');
        expect(vector.outputs['p']!.isValid, sel < 2,
            reason: 'priority case with sel=$sel');
      }
    });

    structureTest('a block reading a signal it assigned earlier', () async {
      final model = await leanDutModel('LeanComb_ReadBack', {'a': 2}, (i) {
        final y = Logic(name: 'y', width: 2);
        final isZero = Logic(name: 'isZero');
        Combinational([
          y < ~i['a']!,
          If(y.eq(0), then: [isZero < 1], orElse: [isZero < 0]),
        ]);
        return {'y': y, 'isZero': isZero};
      });
      final t = model.topName;
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_isZero (a : BitVec 2) :
    ($t a).isZero = BitVec.ofBool (a == 3#2) := by
  ${model.bvDecideTactic()}
''');
      expectSystemVerilogAgrees(model);
    });

    structureTest('ssa form', () async {
      final model = await leanDutModel('LeanComb_Ssa', {'a': 3, 'b': 3}, (i) {
        final y = Logic(name: 'y', width: 3);
        Combinational.ssa((s) => [
              s(y) < i['a'],
              s(y) < s(y) + i['b'],
              s(y) < s(y) + 1,
            ]);
        return {'y': y};
      });
      final t = model.topName;
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_y (a b : BitVec 3) : ($t a b).y = a + b + 1#3 := by
  ${model.bvDecideTactic()}
''');
      expectSystemVerilogAgrees(model);
    });
  });

  group('FlipFlop', () {
    structureTest('enable, reset, and reset value variants', () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanDutModel(
          'LeanFlop_Variants', {'clk': 1, 'reset': 1, 'en': 1, 'd': 4, 'rv': 4},
          (i) {
        final clk = i['clk']!;
        final reset = i['reset']!;
        final en = i['en']!;
        final d = i['d']!;
        return {
          'plain': flop(clk, d),
          'enabled': flop(clk, d, en: en),
          'cleared': flop(clk, d, reset: reset),
          'preset': flop(clk, d, reset: reset, resetValue: 5),
          'loaded': flop(clk, d, reset: reset, resetValue: i['rv']),
          'full': flop(clk, d, en: en, reset: reset, resetValue: 3),
          'async': flop(clk, d, reset: reset, asyncReset: true),
        };
      }, signals: {'clk': clk});
      final t = model.topName;
      final guards = await leanRandomCosim(model, clk);
      expectSystemVerilogAgrees(model, clk: clk);
      await expectLeanProofs(model, '''
$guards
theorem ${t}_next (s : $t.State) (clk reset en : BitVec 1) (d rv : BitVec 4) :
    ($t.step s clk reset en d rv).plain = d ∧
    ($t.step s clk reset en d rv).enabled
      = (if en = 1#1 then d else s.enabled) ∧
    ($t.step s clk reset en d rv).cleared
      = (if reset = 1#1 then 0#4 else d) ∧
    ($t.step s clk reset en d rv).preset
      = (if reset = 1#1 then 5#4 else d) ∧
    ($t.step s clk reset en d rv).loaded
      = (if reset = 1#1 then rv else d) ∧
    ($t.step s clk reset en d rv).full
      = (if reset = 1#1 then 3#4 else if en = 1#1 then d else s.full) ∧
    ($t.step s clk reset en d rv).async
      = (if reset = 1#1 then 0#4 else d) := by
  ${model.bvDecideTactic()}

/-- Synchronous outputs are the registered values: they do not depend on
this cycle's inputs. -/
theorem ${t}_registered (s : $t.State) (clk reset en : BitVec 1)
    (d rv : BitVec 4) :
    ($t.out s clk reset en d rv).plain = s.plain ∧
    ($t.out s clk reset en d rv).full = s.full := by
  ${model.bvDecideTactic()}

/-- An asynchronous reset shows at the output in the cycle it is asserted,
without waiting for the clock. -/
theorem ${t}_asynchronous (s : $t.State) (clk reset en : BitVec 1)
    (d rv : BitVec 4) :
    ($t.out s clk reset en d rv).async
      = if reset = 1#1 then 0#4 else s.async := by
  ${model.bvDecideTactic()}
''');
    });
  });

  group('Sequential', () {
    structureTest('simultaneous updates, reset values, and self-reference',
        () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanDutModel(
          'LeanSeq_Swap', {'clk': 1, 'reset': 1, 'load': 1, 'a': 4, 'b': 4},
          (i) {
        final x = Logic(name: 'x', width: 4);
        final y = Logic(name: 'y', width: 4);
        final count = Logic(name: 'count', width: 3);
        Sequential(
            i['clk']!,
            [
              If(i['load']!, then: [
                x < i['a'],
                y < i['b'],
              ], orElse: [
                // Both right-hand sides read the values before the edge.
                x < y,
                y < x,
              ]),
              count < count + 1,
            ],
            reset: i['reset'],
            resetValues: {count: 5, x: 1});
        return {'x': x, 'y': y, 'count': count};
      }, signals: {'clk': clk});
      final t = model.topName;
      final guards = await leanRandomCosim(model, clk);
      expectSystemVerilogAgrees(model, clk: clk);
      await expectLeanProofs(model, '''
$guards
theorem ${t}_swap (s : $t.State) (clk : BitVec 1) (a b : BitVec 4) :
    ($t.step s clk 0#1 0#1 a b).x = s.y ∧
    ($t.step s clk 0#1 0#1 a b).y = s.x ∧
    ($t.step s clk 0#1 0#1 a b).count = s.count + 1#3 := by
  ${model.bvDecideTactic()}

theorem ${t}_swap_twice (s : $t.State) (c0 c1 : BitVec 1)
    (a0 b0 a1 b1 : BitVec 4) :
    ($t.step ($t.step s c0 0#1 0#1 a0 b0) c1 0#1 0#1 a1 b1).x = s.x := by
  ${model.bvDecideTactic()}

theorem ${t}_reset (s : $t.State) (clk load : BitVec 1) (a b : BitVec 4) :
    ($t.step s clk 1#1 load a b).x = 1#4 ∧
    ($t.step s clk 1#1 load a b).y = 0#4 ∧
    ($t.step s clk 1#1 load a b).count = 5#3 := by
  ${model.bvDecideTactic()}
''');
    });
  });

  group('FiniteStateMachine', () {
    structureTest('matches simulation and never leaves its defined states',
        () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanDutModel(
          'LeanFsm_Handshake', {'clk': 1, 'reset': 1, 'start': 1, 'stop': 1},
          (i) {
        final active = Logic(name: 'active');
        final finished = Logic(name: 'finished');
        final fsm = FiniteStateMachine<LeanTestFsmState>(
            i['clk']!, i['reset']!, LeanTestFsmState.idle, [
          State(LeanTestFsmState.idle, events: {
            i['start']!: LeanTestFsmState.busy,
          }, actions: [
            active < 0,
            finished < 0,
          ]),
          State(LeanTestFsmState.busy, events: {
            i['stop']!: LeanTestFsmState.done,
          }, actions: [
            active < 1,
            finished < 0,
          ]),
          State(LeanTestFsmState.done, events: {
            Const(1): LeanTestFsmState.idle,
          }, actions: [
            active < 0,
            finished < 1,
          ]),
        ]);
        return {
          'active': active,
          'finished': finished,
          'state': fsm.currentState,
        };
      }, signals: {'clk': clk});
      final t = model.topName;
      expect(model.topDefinition.source, contains('currentState : BitVec 2'));
      final guards = await leanRandomCosim(model, clk, cycles: 96);
      expectSystemVerilogAgrees(model, clk: clk);
      await expectLeanProofs(model, '''
$guards
/-- The state register holds one of the three defined encodings. -/
def ${t}_Legal (s : $t.State) : Prop := BitVec.ule s.currentState 2#2 = true

theorem ${t}_legal_step (s : $t.State) (i : $t.In) (h : ${t}_Legal s) :
    ${t}_Legal ($t.stepIn s i) := by
  obtain ⟨clk, reset, start, stop⟩ := i
  simp only [${t}_Legal, $t.stepIn, $t.cycleIn, $t.cycle] at h ⊢
  bv_decide

/-- Reset establishes legality from any state at all. -/
theorem ${t}_legal_reset (s : $t.State) (clk start stop : BitVec 1) :
    ${t}_Legal ($t.step s clk 1#1 start stop) := by
  simp only [${t}_Legal, $t.step, $t.cycle]
  bv_decide

/-- Hence legality holds after reset followed by any input sequence of any
length: an unbounded property, by induction over the run. -/
theorem ${t}_always_legal (s : $t.State) (clk start stop : BitVec 1)
    (inputs : List $t.In) :
    ${t}_Legal ($t.runState ($t.step s clk 1#1 start stop) inputs) :=
  runState_invariant $t.stepIn ${t}_Legal ${t}_legal_step inputs _
    (${t}_legal_reset s clk start stop)

/-- The transitions out of each state, with reset low. -/
theorem ${t}_transitions (s : $t.State) (clk start stop : BitVec 1) :
    (s.currentState = 0#2 → ($t.step s clk 0#1 start stop).currentState
      = if start = 1#1 then 1#2 else 0#2) ∧
    (s.currentState = 1#2 → ($t.step s clk 0#1 start stop).currentState
      = if stop = 1#1 then 2#2 else 1#2) ∧
    (s.currentState = 2#2 → ($t.step s clk 0#1 start stop).currentState
      = 0#2) := by
  ${model.bvDecideTactic()}

/-- `finished` is asserted exactly in the `done` state. -/
theorem ${t}_finished (s : $t.State) (clk reset start stop : BitVec 1)
    (h : ${t}_Legal s) :
    ($t.out s clk reset start stop).finished
      = BitVec.ofBool (s.currentState == 2#2) := by
  simp only [${t}_Legal] at h
  ${model.bvDecideTactic()}
''');
    });
  });

  group('Pipeline', () {
    structureTest('three registered stages add three with a latency of three',
        () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanDutModel(
          'LeanPipe_AddThree', {'clk': 1, 'reset': 1, 'a': 4}, (i) {
        final a = i['a']!;
        final pipeline = Pipeline(i['clk']!,
            stages: [
              for (var stage = 0; stage < 3; stage++)
                (p) => [p.get(a) < p.get(a) + 1],
            ],
            reset: i['reset']);
        return {'y': pipeline.get(a)};
      }, signals: {'clk': clk});
      final t = model.topName;
      final guards = await leanRandomCosim(model, clk);
      expectSystemVerilogAgrees(model, clk: clk);
      await expectLeanProofs(model, '''
$guards
theorem ${t}_latency (s : $t.State) (c0 c1 c2 c3 : BitVec 1)
    (a0 a1 a2 a3 : BitVec 4) :
    ($t.out ($t.step ($t.step ($t.step s c0 0#1 a0) c1 0#1 a1) c2 0#1 a2)
        c3 0#1 a3).y = a0 + 3#4 := by
  ${model.bvDecideTactic()}
''');
    });
  });

  group('Pipeline with control', () {
    structureTest(
        'a stalled stage holds and the rest of the pipeline is unchanged',
        () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanDutModel(
          'LeanPipe_Stall', {'clk': 1, 'reset': 1, 'stall': 1, 'a': 4}, (i) {
        final a = i['a']!;
        final pipeline = Pipeline(i['clk']!,
            stages: [
              (p) => [p.get(a) < p.get(a) + 1],
              (p) => [p.get(a) < p.get(a) + 1],
            ],
            stalls: [null, i['stall']],
            reset: i['reset']);
        return {'y': pipeline.get(a)};
      }, signals: {'clk': clk});
      final t = model.topName;
      final guards = await leanRandomCosim(model, clk);
      expectSystemVerilogAgrees(model, clk: clk);
      await expectLeanProofs(model, '''
$guards
theorem ${t}_flowing (s : $t.State) (c0 c1 c2 : BitVec 1)
    (a0 a1 a2 : BitVec 4) :
    ($t.out ($t.step ($t.step s c0 0#1 0#1 a0) c1 0#1 0#1 a1)
        c2 0#1 0#1 a2).y = a0 + 2#4 := by
  ${model.bvDecideTactic()}

/-- While the second stage is stalled its output does not change. -/
theorem ${t}_stalled (s : $t.State) (c0 c1 r1 s1 : BitVec 1)
    (a0 a1 : BitVec 4) :
    ($t.out ($t.step s c0 0#1 1#1 a0) c1 r1 s1 a1).y
      = ($t.out s c0 0#1 1#1 a0).y := by
  ${model.bvDecideTactic()}
''');
    });

    structureTest('ReadyValidPipeline delivers a valid item after its stages',
        () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanDutModel('LeanPipe_ReadyValid',
          {'clk': 1, 'reset': 1, 'valid': 1, 'ready': 1, 'a': 4}, (i) {
        final a = i['a']!;
        final pipeline = ReadyValidPipeline(i['clk']!, i['valid']!, i['ready']!,
            stages: [
              (p) => [p.get(a) < p.get(a) + 1],
              (p) => [p.get(a) < p.get(a) + 1],
            ],
            reset: i['reset']);
        return {
          'y': pipeline.get(a),
          'validOut': pipeline.validPipeOut,
          'readyIn': pipeline.readyPipeIn,
        };
      }, signals: {'clk': clk});
      final t = model.topName;
      final guards = await leanRandomCosim(model, clk, cycles: 96);
      expectSystemVerilogAgrees(model, clk: clk);
      await expectLeanProofs(model, '''
$guards
/-- After reset, with the receiver ready, an item offered at cycle 0 emerges
valid and transformed two cycles later. -/
theorem ${t}_latency (s : $t.State) (c c0 c1 c2 v v1 v2 r : BitVec 1)
    (a a0 a1 a2 : BitVec 4) :
    ($t.out ($t.step ($t.step ($t.step s c 1#1 v r a) c0 0#1 1#1 1#1 a0)
        c1 0#1 v1 1#1 a1) c2 0#1 v2 1#1 a2).validOut = 1#1 ∧
    ($t.out ($t.step ($t.step ($t.step s c 1#1 v r a) c0 0#1 1#1 1#1 a0)
        c1 0#1 v1 1#1 a1) c2 0#1 v2 1#1 a2).y = a0 + 2#4 := by
  ${model.bvDecideTactic()}

/-- Reset leaves nothing valid at the output. -/
theorem ${t}_reset_empty (s : $t.State) (c c0 v v0 r r0 : BitVec 1)
    (a a0 : BitVec 4) :
    ($t.out ($t.step s c 1#1 v r a) c0 0#1 v0 r0 a0).validOut = 0#1 := by
  ${model.bvDecideTactic()}
''');
    });
  });

  group('Sequential on the falling edge', () {
    structureTest('is modeled as one step per clock cycle', () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanDutModel(
          'LeanSeq_FallingEdge', {'clk': 1, 'reset': 1, 'd': 3}, (i) {
        final q = Logic(name: 'q', width: 3);
        Sequential.multi([], [q < i['d']],
            negedgeTriggers: [i['clk']!], reset: i['reset']);
        return {'q': q};
      }, signals: {'clk': clk});
      final t = model.topName;
      final guards = await leanRandomCosim(model, clk, fallingEdge: true);
      expectSystemVerilogAgrees(model, clk: clk, fallingEdge: true);
      await expectLeanProofs(model, '''
$guards
theorem ${t}_next (s : $t.State) (clk reset : BitVec 1) (d : BitVec 3) :
    ($t.step s clk reset d).q = if reset = 1#1 then 0#3 else d := by
  ${model.bvDecideTactic()}
''');
    });
  });

  group('Structured signals', () {
    structureTest('structured flip-flops, multiplexers, and assignments',
        () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanModelOf(_StructuredState(
          clk, Logic(name: 'reset'), Logic(name: 'sel'), _Pair(name: 'p')));
      final t = model.topName;
      final guards = await leanRandomCosim(model, clk);
      expectSystemVerilogAgrees(model, clk: clk);
      await expectLeanProofs(model, '''
$guards
theorem ${t}_registered (s : $t.State) (c c1 r1 e1 : BitVec 1)
    (reset sel : BitVec 1) (p p1 : BitVec 5) :
    ($t.out ($t.step s c reset sel p) c1 r1 e1 p1).registered
      = if reset = 1#1 then 0#5 else p := by
  ${model.bvDecideTactic()}

theorem ${t}_chosen (s : $t.State) (c reset sel : BitVec 1) (p : BitVec 5) :
    ($t.out s c reset sel p).chosen
      = if sel = 1#1 then p else ($t.out s c reset sel p).registered := by
  ${model.bvDecideTactic()}

theorem ${t}_passed (s : $t.State) (c reset sel : BitVec 1) (p : BitVec 5) :
    ($t.out s c reset sel p).passed = p := by
  ${model.bvDecideTactic()}

theorem ${t}_assigned (s : $t.State) (c c1 r1 e1 : BitVec 1)
    (reset sel : BitVec 1) (p p1 : BitVec 5) :
    ($t.out ($t.step s c reset sel p) c1 r1 e1 p1).assigned
      = if reset = 1#1 then 0#5 else if sel = 1#1 then p
        else ($t.out s c reset sel p).registered := by
  ${model.bvDecideTactic()}
''');
    });

    structureTest('interface ports', () async {
      final model = await leanModelOf(_InterfaceDut(PairInterface(
          portsFromProvider: [Logic.port('data', 3), Logic.port('valid')],
          portsFromConsumer: [Logic.port('ready')])));
      final t = model.topName;
      expect(model.top.inputs.keys, ['data', 'valid']);
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_ready (data : BitVec 3) (valid : BitVec 1) :
    ($t data valid).ready = ~~~valid ||| BitVec.ofBool (data != 0#3) ∧
    ($t data valid).echo = data := by
  ${model.bvDecideTactic()}
''');
      expectSystemVerilogAgrees(model);
    });

    structureTest('LogicStructure and LogicArray ports pack and unpack',
        () async {
      final model = await leanModelOf(_StructuredPorts(_Pair(name: 'p'),
          LogicArray([3], 1, name: 'items'), Logic(name: 'sel')));
      final t = model.topName;
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_fields (p : BitVec 5) (items : BitVec 3) (sel : BitVec 1) :
    ($t p items sel).flat = p ∧
    ($t p items sel).middle = items.extractLsb' 1 1 ∧
    ($t p items sel).swapped = items.extractLsb' 0 1 ++
      items.extractLsb' 1 1 ++ items.extractLsb' 2 1 ∧
    ($t p items sel).q.extractLsb' 2 3 = p.extractLsb' 2 3 + 1#3 := by
  ${model.bvDecideTactic()}
''');
      expectSystemVerilogAgrees(model);
    });
  });

  group('Typed arrays', () {
    structureTest('a port that is an array of structures', () async {
      final model = await leanModelOf(_TypedArrayPorts(
          TypedLogicArray<_Pair, LogicValue>([2], _Pair.new, name: 'entries'),
          Logic(name: 'sel')));
      final t = model.topName;
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_fields (entries : BitVec 10) (sel : BitVec 1) :
    ($t entries sel).chosen = (if sel = 1#1 then entries.extractLsb' 5 5
      else entries.extractLsb' 0 5) ∧
    ($t entries sel).los = entries.extractLsb' 5 2 ++
      entries.extractLsb' 0 2 ∧
    ($t entries sel).copied = entries := by
  ${model.bvDecideTactic()}
''');
      expectSystemVerilogAgrees(model);
    });
  });

  group('Hierarchy', () {
    structureTest('children with Moore and Mealy outputs compose', () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await leanModelOf(
          _Chain(clk, Logic(name: 'reset'), Logic(name: 'd', width: 3)));
      final t = model.topName;
      // One shared definition for each child, used twice.
      expect(model.definitionNames, hasLength(3));
      expect(model.topDefinition.source, contains('.moore s.first'));
      final guards = await leanRandomCosim(model, clk);
      expectSystemVerilogAgrees(model, clk: clk);
      await expectLeanProofs(model, '''
$guards
/-- The second stage holds whenever the first reports no change. -/
theorem ${t}_hold (s : $t.State) (clk : BitVec 1) (d : BitVec 3)
    (h : d + 1#3 = s.first.q) :
    ($t.step s clk 0#1 d).second.q = s.second.q := by
  ${model.bvDecideTactic()}

theorem ${t}_advance (s : $t.State) (clk : BitVec 1) (d : BitVec 3)
    (h : d + 1#3 ≠ s.first.q) :
    ($t.step s clk 0#1 d).second.q = s.first.q + 1#3 := by
  ${model.bvDecideTactic()}
''');
    });
  });

  group('Generated files', () {
    structureTest('a child whose outputs are unused is left out', () async {
      final model = await leanModelOf(_UnusedChild(Logic(name: 'a', width: 3)));
      final t = model.topName;
      // ROHD reports a definition for every submodule; one the top never
      // refers to is not imported, so naming it would break the unfolding.
      expect(model.definitionNames, hasLength(2));
      expect(model.definitionNames,
          isNot(contains(startsWith('LeanTestUnused_'))));
      await expectLeanProofs(model, '''
${model.exhaustiveGuards()}
theorem ${t}_increments (a : BitVec 3) : ($t a).y = a + 1#3 := by
  ${model.bvDecideTactic()}
''');
    });

    structureTest('a wide structure has no extensionality lemma', () async {
      const narrow = LeanSynthesizer.maxExtensionalFields;
      for (final width in [narrow, narrow + 1]) {
        final model =
            await leanModelOf(_ManyOutputs(Logic(name: 'a', width: width)));
        final source = model.topDefinition.source;
        expect(source.contains('@[ext] structure'), width == narrow);
        expect(source.contains('DecidableEq'), width == narrow);
        final t = model.topName;
        await expectLeanProofs(model, '''
${model.sampledGuards()}
theorem ${t}_top (a : BitVec $width) :
    ($t a).y${width - 1} = BitVec.ofBool a.msb := by
  ${model.bvDecideTactic()}
''');
      }
    });

    structureTest('a bundle holds each definition once and stands alone',
        () async {
      LeanSection section(LeanModel model, String body) => (
            model: model,
            others: const [],
            body: body,
            imports: const [],
            opens: const []
          );
      final first = await leanModelOf(_UnusedChild(Logic(name: 'a', width: 3)));
      final second =
          await leanModelOf(_UnusedChild(Logic(name: 'a', width: 3)));
      final bundle = LeanModel.bundle('LeanTestBundle',
          [section(first, '-- first'), section(second, '-- second')]);
      // A definition beneath the top is there once, in the shared
      // namespace. Each check has the top to itself, in its own namespace,
      // so that checks of same-named models cannot collide.
      final child = first.definitions.first.name;
      expect(child, isNot(first.topName));
      expect('structure $child.Out'.allMatches(bundle.contents), hasLength(1));
      expect('structure ${first.topName}.Out'.allMatches(bundle.contents),
          hasLength(2));
      expect(bundle.contents, contains('namespace Rohd.Gen.Check1\n'));
      expect(bundle.contents, contains('namespace Rohd.Gen.Check2\n'));
      expect(bundle.contents, contains('-- second'));
      expect(bundle.contents, isNot(contains('import Rohd.Gen.')));
      // Lean's elaborator is loaded only for the checks that need it.
      expect(bundle.contents, isNot(contains('import Rohd.Tactics')));
      expect(
          LeanModel.bundle('LeanTestBundle', [section(first, 'bv1_cases')])
              .contents,
          contains('import Rohd.Tactics\n'));

      // Two models of different hardware with one name are kept apart.
      final other = _UnusedChild(Logic(name: 'a', width: 4));
      await other.build();
      final renamed = LeanModel(other, name: first.topName);
      await (LeanChecks()
            ..add(
                first,
                'example (a : BitVec 3) : (${first.topName} a).y = '
                'a + 1#3 := by\n  ${first.bvDecideTactic()}')
            ..add(
                renamed,
                'example (a : BitVec 4) : (${first.topName} a).y = '
                'a + 1#4 := by\n  ${renamed.bvDecideTactic()}'))
          .run();
    });

    structureTest('definitions import only the definitions they use', () async {
      final model = await leanModelOf(_UnusedChild(Logic(name: 'a', width: 3)));
      for (final definition in model.definitions) {
        expect(definition.source, contains('import Rohd.Core\n'));
        expect(definition.source, isNot(contains('import Rohd.Prelude')));
      }
    });
  });

  group('Checks reject a model that disagrees with ROHD', () {
    structureTest('combinational', () async {
      Future<LeanModel> dut(Logic Function(Logic a, Logic b) f) => leanDutModel(
          'LeanTeeth_Gate',
          {'a': 2, 'b': 2},
          (i) => {'y': f(i['a']!, i['b']!)});
      final reference = (await dut((a, b) => a & b)).exhaustiveGuards();
      await (LeanChecks()..add(await dut((a, b) => a | b), reference))
          .expectRejected('did not evaluate to `true`');
    });

    structureTest('sequential', () async {
      Future<(LeanModel, Logic)> dut({required bool useEnable}) async {
        final clk = SimpleClockGenerator(10).clk;
        final model = await leanDutModel(
            'LeanTeeth_Flop',
            {'clk': 1, 'reset': 1, 'en': 1, 'd': 3},
            (i) => {
                  'q': flop(i['clk']!, i['d']!,
                      en: useEnable ? i['en'] : null, reset: i['reset'])
                },
            signals: {'clk': clk});
        return (model, clk);
      }

      final (enabled, clk) = await dut(useEnable: true);
      final reference = await leanRandomCosim(enabled, clk);
      await Simulator.reset();
      final (ungated, _) = await dut(useEnable: false);
      await (LeanChecks()..add(ungated, reference))
          .expectRejected('did not evaluate to `true`');
    });

    structureTest('a false theorem, with a counterexample', () async {
      final model = await leanDutModel(
          'LeanTeeth_Theorem', {'a': 4}, (i) => {'y': i['a']! + 1});
      final t = model.topName;
      await (LeanChecks()..add(model, '''
theorem ${t}_wrong (a : BitVec 4) : BitVec.ult a ($t a).y = true := by
  ${model.bvDecideTactic()}
''')).expectRejected('a = 15#4');
    });

    structureTest('a proof left as sorry', () async {
      // Lean accepts `sorry` with a warning, so it has to be looked for.
      final model = await leanDutModel(
          'LeanTeeth_Sorry', {'a': 4}, (i) => {'y': i['a']! + 1});
      final t = model.topName;
      final checks = LeanChecks()..add(model, '''
theorem ${t}_unproved (a : BitVec 4) : ($t a).y = a := by
  sorry
''');
      final result = await checks.build();
      if (result != null) {
        expect(result.exitCode, isNot(0));
        expect(result.output, contains('sorry'));
      }
    });

    structureTest('a solver-checked proof audited as kernel-checked', () async {
      final model = await leanDutModel(
          'LeanTeeth_Audit', {'a': 8, 'b': 8}, (i) => {'y': i['a']! * i['b']});
      final t = model.topName;
      await (LeanChecks()..add(model, '''
theorem ${t}_commutes (a b : BitVec 8) : ($t a b).y = ($t b a).y := by
  ${model.bvDecideTactic()}

${model.kernelCheckedAudit('${t}_commutes')}
''')).expectRejected("beyond Lean's standard ones");
    });
  });

  group('Unsupported constructs are rejected', () {
    Matcher rejects(String fragment) => throwsA(isA<LeanSynthesisException>()
        .having((e) => e.message, 'message', contains(fragment)));

    structureTest('X constants, unless modeled as zero', () async {
      Map<String, Logic> build(Map<String, Logic> i) => {
            'y': mux(
                i['a']![0], Const(LogicValue.filled(4, LogicValue.x)), i['a']!)
          };
      final strict = LeanTestDut(
          'LeanUnsupported_X', {'a': Logic(name: 'a', width: 4)}, build);
      await strict.build();
      expect(() => LeanModel(strict), rejects('X/Z'));
      final zeroed = LeanModel(strict,
          synthesizer: LeanSynthesizer(invalidConstantsAsZero: true));
      expect(zeroed.topDefinition.source, contains('0#4'));
    });

    structureTest('behavior defined only as SystemVerilog', () async {
      final dut = LeanTestDut(
          'LeanUnsupported_OpaqueParent',
          {'a': Logic(name: 'a')},
          (i) => {'y': _OpaqueLeaf(i['a']!).output('y')});
      await dut.build();
      expect(() => LeanModel(dut), rejects('no driver'));
    });

    structureTest('more than one clock', () async {
      final dut = LeanTestDut('LeanUnsupported_TwoClocks', {
        'clkA': Logic(name: 'clkA'),
        'clkB': Logic(name: 'clkB'),
        'd': Logic(name: 'd'),
      }, (i) {
        final q = Logic(name: 'q');
        Sequential.multi([i['clkA']!, i['clkB']!], [q < i['d']]);
        return {'q': q};
      });
      await dut.build();
      expect(() => LeanModel(dut), rejects('Multiple clocks'));
    });

    structureTest('a combinational loop', () async {
      final dut = LeanTestDut(
          'LeanUnsupported_Loop', {'a': Logic(name: 'a', width: 2)}, (i) {
        final y = Logic(name: 'y', width: 2);
        Combinational([y < (y ^ i['a']!)]);
        return {'y': y};
      });
      await dut.build();
      expect(() => LeanModel(dut), rejects('Combinational loop'));
    });

    structureTest('tri-state buffers', () async {
      final dut = LeanTestDut(
          'LeanUnsupported_TriState',
          {'a': Logic(name: 'a'), 'en': Logic(name: 'en')},
          (i) => {'y': TriStateBuffer(i['a']!, enable: i['en']!).out});
      await dut.build();
      expect(() => LeanModel(dut), throwsA(isA<LeanSynthesisException>()));
    });

    structureTest('a clock generator inside the design', () async {
      final dut = LeanTestDut(
          'LeanUnsupported_ClockGenerator',
          {'d': Logic(name: 'd')},
          (i) => {'q': flop(SimpleClockGenerator(10).clk, i['d']!)});
      await dut.build();
      expect(() => LeanModel(dut), rejects('no driver'));
    });

    structureTest('an asynchronous reset to a value that is not constant',
        () async {
      // Such a register follows its reset value for as long as the reset is
      // asserted, which a single state update per cycle does not describe.
      final widths = {'clk': 1, 'reset': 1, 'd': 2, 'rv': 2};
      final flopped = LeanTestDut(
          'LeanUnsupported_AsyncFlop',
          {for (final e in widths.entries) e.key: Logic(width: e.value)},
          (i) => {
                'q': flop(i['clk']!, i['d']!,
                    reset: i['reset'], resetValue: i['rv'], asyncReset: true)
              });
      await flopped.build();
      expect(() => LeanModel(flopped), rejects('non-constant'));
      final block = LeanTestDut('LeanUnsupported_AsyncBlock',
          {for (final e in widths.entries) e.key: Logic(width: e.value)}, (i) {
        final q = Logic(name: 'q', width: 2);
        Sequential(i['clk']!, [q < i['d']],
            reset: i['reset'], asyncReset: true, resetValues: {q: i['rv']});
        return {'q': q};
      });
      await block.build();
      expect(() => LeanModel(block), rejects('non-constant'));
    });

    test('comparing a module that has no outputs with simulation', () async {
      // There is nothing to compare, and a check that compared nothing
      // would pass whatever the model said.
      final dut = LeanTestDut('LeanUnsupported_NoOutputs',
          {'a': Logic(name: 'a', width: 4)}, (i) => {});
      await dut.build();
      final model = LeanModel(dut);
      expect(model.exhaustiveGuards, rejects('no outputs'));
      expect(model.sampledGuards, rejects('no outputs'));
    });

    structureTest('bidirectional ports', () async {
      final net = LogicNet(name: 'bus');
      final dut = _InOutDut(net);
      await dut.build();
      expect(() => LeanModel(dut), rejects('inOut'));
    });
  });

  test('every ROHD structural construct is modeled by a test above', () {
    if (ran < declared) {
      markTestSkipped('Run the whole file to check construct coverage.');
      return;
    }
    expect(leanConstructsSeen, containsAll(leanRequiredConstructs));
  });
}

class _InOutDut extends Module {
  _InOutDut(LogicNet bus) : super(definitionName: 'LeanUnsupported_InOut') {
    addInOut('bus', bus);
  }
}
