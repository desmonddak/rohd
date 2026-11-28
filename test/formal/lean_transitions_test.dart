// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_transitions_test.dart
// Exhaustive transition checking: every state and input of small sequential
// designs is simulated in ROHD and compared with one step of the Lean model.
//
// 2026 November 24
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Lean checks take minutes when nothing has been checked before.
@TestOn('vm')
@Timeout(Duration(minutes: 20))
library;

import 'dart:async';
import 'dart:io';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

enum LeanStepFsmState { idle, busy, done }

/// A two-field structure small enough to enumerate.
class _Bits extends LogicStructure {
  _Bits({String? name})
      : super([Logic(name: 'lo'), Logic(name: 'hi')], name: name ?? 'bits');

  @override
  _Bits clone({String? name}) => _Bits(name: name);
}

/// A structure held in a typed flip-flop and assigned as a whole inside a
/// conditional block.
class _StructuredState extends Module {
  _StructuredState(Logic clk, Logic reset, Logic sel, _Bits p)
      : super(definitionName: 'LeanStep_Structured') {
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
    addTypedOutput('chosen', p.clone) <= mux<_Bits>(sel, p, registered);
    addTypedOutput('assigned', p.clone) <= assigned;
  }
}

/// A register with a registered output and an input-dependent one.
class _Stage extends Module {
  Logic get q => output('q');
  Logic get same => output('same');

  _Stage(Logic clk, Logic reset, Logic en, Logic d, {required super.name})
      : super(definitionName: 'LeanStep_Stage') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    en = addInput('en', en);
    d = addInput('d', d, width: d.width);
    addOutput('q', width: d.width) <= flop(clk, d, en: en, reset: reset);
    addOutput('same') <= d.eq(q);
  }
}

/// Two stages, the second enabled by the first's input-dependent output.
class _Chain extends Module {
  _Chain(Logic clk, Logic reset, Logic d)
      : super(definitionName: 'LeanStep_Chain') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    d = addInput('d', d, width: d.width);
    final first = _Stage(clk, reset, Const(1), d + 1, name: 'first');
    final second = _Stage(clk, reset, ~first.same, first.q + 1, name: 'second');
    addOutput('q', width: d.width) <= second.q;
    addOutput('settled') <= first.same & second.same;
  }
}

/// A register whose output follows an asynchronous reset at once.
class _AsyncRegister extends Module {
  Logic get q => output('q');

  _AsyncRegister(Logic clk, Logic reset, Logic d)
      : super(definitionName: 'LeanStep_AsyncRegister', name: 'register') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    d = addInput('d', d, width: d.width);
    addOutput('q', width: d.width) <=
        flop(clk, d, reset: reset, resetValue: 1, asyncReset: true);
  }
}

/// A counter whose register is a child: the child's data input is computed
/// from its output, which depends on the reset but not on the data.
class _AsyncCounter extends Module {
  _AsyncCounter(Logic clk, Logic reset, Logic load, Logic d)
      : super(definitionName: 'LeanStep_AsyncCounter') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    load = addInput('load', load);
    d = addInput('d', d, width: d.width);
    final next = Logic(name: 'next', width: d.width);
    final register = _AsyncRegister(clk, reset, next);
    next <= mux(load, d, register.q + 1);
    addOutput('count', width: d.width) <= register.q;
  }
}

/// A register with two outputs that each depend on a different input.
class _Cross extends Module {
  Logic get fromA => output('fromA');
  Logic get fromB => output('fromB');

  _Cross(Logic clk, Logic reset, Logic a, Logic b)
      : super(definitionName: 'LeanStep_Cross', name: 'cross') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    final q = flop(clk, b, reset: reset);
    addOutput('fromA', width: a.width) <= a ^ q;
    addOutput('fromB', width: a.width) <= b + q;
  }
}

/// Feeds one output of a child back into the input its other output
/// depends on, which is not a combinational loop.
class _CrossLoop extends Module {
  _CrossLoop(Logic clk, Logic reset, Logic x)
      : super(definitionName: 'LeanStep_CrossLoop') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    x = addInput('x', x, width: x.width);
    final back = Logic(name: 'back', width: x.width);
    final cross = _Cross(clk, reset, x, back);
    back <= cross.fromA;
    addOutput('y', width: x.width) <= cross.fromB;
    addOutput('z', width: x.width) <= cross.fromA;
  }
}

/// More registers than a structure is given decidable equality for.
class _ManyRegisters extends Module {
  _ManyRegisters(Logic clk, Logic d)
      : super(name: 'many', definitionName: 'LeanTestManyRegisters') {
    clk = addInput('clk', clk);
    d = addInput('d', d, width: d.width);
    var held = d;
    for (var index = 0;
        index <= LeanSynthesizer.maxExtensionalFields;
        index++) {
      held = Logic(name: 'held_$index', width: d.width)..gets(flop(clk, held));
    }
    addOutput('q', width: d.width) <= held;
  }
}

/// A module with a large state, inside another.
class _AroundMany extends Module {
  _AroundMany(Logic clk, Logic d)
      : super(name: 'around', definitionName: 'LeanTestAroundMany') {
    clk = addInput('clk', clk);
    d = addInput('d', d, width: d.width);
    addOutput('q', width: d.width) <=
        flop(clk, _ManyRegisters(clk, d).output('q'));
  }
}

Future<LeanModel> _dut(
        String name, Logic clk, Map<String, int> widths, LeanDutBuilder build,
        {LeanSynthesizer? synthesizer}) =>
    leanDutModel('LeanStep_$name', {'clk': 1, ...widths}, build,
        signals: {'clk': clk}, synthesizer: synthesizer);

/// Small versions of each sequential structure, each built on the clock it
/// is given and sized so that every combination of state and input can be
/// simulated.
final Map<String, Future<LeanModel> Function(Logic clk)> _designs = {
  'flip-flop variants': (clk) =>
      _dut('Flops', clk, {'reset': 1, 'en': 1, 'd': 1, 'rv': 1}, (i) {
        final clk = i['clk']!;
        final reset = i['reset']!;
        final en = i['en']!;
        final d = i['d']!;
        return {
          'plain': flop(clk, d),
          'enabled': flop(clk, d, en: en),
          'cleared': flop(clk, d, reset: reset),
          'preset': flop(clk, d, reset: reset, resetValue: 1),
          'loaded': flop(clk, d, reset: reset, resetValue: i['rv']),
          'full': flop(clk, d, en: en, reset: reset, resetValue: 1),
          'async': flop(clk, d, reset: reset, asyncReset: true),
        };
      }),
  'Sequential with simultaneous updates': (clk) =>
      _dut('Swap', clk, {'reset': 1, 'load': 1, 'a': 1, 'b': 1}, (i) {
        final x = Logic(name: 'x');
        final y = Logic(name: 'y');
        final count = Logic(name: 'count', width: 3);
        Sequential(
            i['clk']!,
            [
              If(i['load']!, then: [
                x < i['a'],
                y < i['b'],
              ], orElse: [
                x < y,
                y < x,
              ]),
              count < count + 1,
            ],
            reset: i['reset'],
            resetValues: {count: 5, x: 1});
        return {'x': x, 'y': y, 'count': count};
      }),
  'Sequential with an asynchronous reset': (clk) =>
      _dut('Async', clk, {'reset': 1, 'en': 1, 'd': 2}, (i) {
        final held = Logic(name: 'held', width: 2);
        final count = Logic(name: 'count', width: 2);
        final free = Logic(name: 'free', width: 2);
        Sequential(
            i['clk']!,
            [
              If(i['en']!, then: [held < i['d']]),
              count < count + 1,
              free < i['d'],
            ],
            reset: i['reset'],
            asyncReset: true,
            resetValues: {held: 2, count: 1});
        // Reading the registers shows the reset before the clock edge.
        return {
          'held': held,
          'count': count,
          'free': free,
          'sum': held + count,
        };
      }),
  'structured flip-flops and assignments': (clk) => leanModelOf(
      _StructuredState(
          clk, Logic(name: 'reset'), Logic(name: 'sel'), _Bits(name: 'p'))),
  'assignment helpers, each signal assigned once': (clk) =>
      _dut('Helpers', clk, {'reset': 1, 'en': 1}, (i) {
        final count = Logic(name: 'count', width: 2);
        final scaled = Logic(name: 'scaled', width: 3);
        final halved = Logic(name: 'halved', width: 3);
        Sequential(
            i['clk']!,
            [
              If(i['en']!, then: [count.incr()], orElse: [count.decr(val: 2)]),
              scaled.mulAssign(3),
              halved.divAssign(2),
            ],
            reset: i['reset'],
            resetValues: {scaled: 1, halved: 7},
            allowMultipleAssignments: false);
        return {'count': count, 'scaled': scaled, 'halved': halved};
      }),
  'FiniteStateMachine with setup actions and an asynchronous reset': (clk) =>
      _dut('FsmAsync', clk, {'reset': 1, 'start': 1, 'stop': 1}, (i) {
        final active = Logic(name: 'active');
        final finished = Logic(name: 'finished');
        final fsm = FiniteStateMachine<LeanStepFsmState>(
            i['clk']!,
            i['reset']!,
            LeanStepFsmState.idle,
            [
              State(LeanStepFsmState.idle, events: {
                i['start']!: LeanStepFsmState.busy,
              }, actions: []),
              State(LeanStepFsmState.busy, events: {
                i['stop']!: LeanStepFsmState.done,
              }, actions: [
                active < 1,
              ]),
              State(LeanStepFsmState.done, events: {
                Const(1): LeanStepFsmState.idle,
              }, actions: [
                finished < 1,
              ]),
            ],
            setupActions: [
              active < 0,
              finished < 0,
            ],
            asyncReset: true);
        return {
          'active': active,
          'finished': finished,
          'state': fsm.currentState,
        };
      }),
  'Pipeline with reset values and an asynchronous reset': (clk) =>
      _dut('PipelineAsync', clk, {'reset': 1, 'a': 2}, (i) {
        final a = i['a']!;
        final pipeline = Pipeline(i['clk']!,
            stages: [
              (p) => [p.get(a) < p.get(a) + 1],
              (p) => [p.get(a) < p.get(a) + 1],
            ],
            reset: i['reset'],
            resetValues: {a: 2},
            asyncReset: true);
        return {'y': pipeline.get(a)};
      }),
  'FiniteStateMachine': (clk) =>
      _dut('Fsm', clk, {'reset': 1, 'start': 1, 'stop': 1}, (i) {
        final active = Logic(name: 'active');
        final finished = Logic(name: 'finished');
        final fsm = FiniteStateMachine<LeanStepFsmState>(
            i['clk']!, i['reset']!, LeanStepFsmState.idle, [
          State(LeanStepFsmState.idle, events: {
            i['start']!: LeanStepFsmState.busy,
          }, actions: [
            active < 0,
            finished < 0,
          ]),
          State(LeanStepFsmState.busy, events: {
            i['stop']!: LeanStepFsmState.done,
          }, actions: [
            active < 1,
            finished < 0,
          ]),
          State(LeanStepFsmState.done, events: {
            Const(1): LeanStepFsmState.idle,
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
      }),
  'Pipeline': (clk) => _dut('Pipeline', clk, {'reset': 1, 'a': 2}, (i) {
        final a = i['a']!;
        final pipeline = Pipeline(i['clk']!,
            stages: [
              for (var stage = 0; stage < 3; stage++)
                (p) => [p.get(a) < p.get(a) + 1],
            ],
            reset: i['reset']);
        return {'y': pipeline.get(a)};
      }),
  'Pipeline with a stall': (clk) =>
      _dut('Stall', clk, {'reset': 1, 'stall': 1, 'a': 2}, (i) {
        final a = i['a']!;
        final pipeline = Pipeline(i['clk']!,
            stages: [
              (p) => [p.get(a) < p.get(a) + 1],
              (p) => [p.get(a) < p.get(a) + 1],
            ],
            stalls: [null, i['stall']],
            reset: i['reset']);
        return {'y': pipeline.get(a)};
      }),
  'ReadyValidPipeline': (clk) => _dut(
          'ReadyValid', clk, {'reset': 1, 'valid': 1, 'ready': 1, 'a': 2}, (i) {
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
      }),
  'hierarchy with Moore and Mealy children': (clk) => leanModelOf(
      _Chain(clk, Logic(name: 'reset'), Logic(name: 'd', width: 2))),
  'a child with an asynchronous reset inside a feedback path': (clk) =>
      leanModelOf(_AsyncCounter(clk, Logic(name: 'reset'), Logic(name: 'load'),
          Logic(name: 'd', width: 2))),
  'a child whose input is computed from its other output': (clk) => leanModelOf(
      _CrossLoop(clk, Logic(name: 'reset'), Logic(name: 'x', width: 2))),
  'a width-generic buffer': (clk) => _dut(
          'Buffer', clk, {'reset': 1, 'valid': 1, 'ready': 1, 'd': 1, 'tag': 2},
          (i) {
        final occupied = Logic(name: 'occupied');
        final held = Logic(name: 'held', width: i['d']!.width);
        final heldTag = Logic(name: 'heldTag', width: 2);
        Sequential(
            i['clk']!,
            [
              If(i['valid']! & (~occupied | i['ready']!), then: [
                occupied < 1,
                held < i['d'],
                heldTag < i['tag'],
              ], orElse: [
                If(i['ready']!, then: [occupied < 0]),
              ]),
            ],
            reset: i['reset']);
        return {
          'q': held,
          'qValid': occupied,
          'dReady': ~occupied | i['ready']!,
          'bypass': mux(occupied, held, i['d']!),
          'tagIsZero': heldTag.eq(0),
        };
      }, synthesizer: LeanSynthesizer(genericWidths: true)),
};

/// The number of transitions ROHD leaves undefined, for the designs that
/// have any.
const _undefined = {
  'FiniteStateMachine': 8,
  // An asserted asynchronous reset leaves the unused encoding at once.
  'FiniteStateMachine with setup actions and an asynchronous reset': 4,
};

void main() {
  tearDownAll(closeLeanSession);

  tearDown(() async {
    await Simulator.reset();
  });

  /// Rebuilds the design of [exhaustive], whose every transition has been
  /// simulated, and replays each transition it can make after reset through
  /// the SystemVerilog ROHD generates for it. Returns the replayed model
  /// and its clock.
  Future<(LeanModel, Logic)> expectReachableTransitionsInSystemVerilog(
      LeanModel exhaustive, Future<LeanModel> Function(Logic clk) design,
      {bool fallingEdge = false}) async {
    final table = exhaustive.transitionTable;
    await Simulator.reset();
    final clk = SimpleClockGenerator(10).clk;
    final replayed = await design(clk);
    final taken = await leanTransitionTour(replayed, clk, table,
        fallingEdge: fallingEdge);
    expect(taken, greaterThanOrEqualTo(8));
    expectSystemVerilogAgrees(replayed, clk: clk, fallingEdge: fallingEdge);
    return (replayed, clk);
  }

  group('every transition of the model matches ROHD', () {
    _designs.forEach((name, design) {
      test(name, () async {
        final clk = SimpleClockGenerator(10).clk;
        final model = await design(clk);
        final guards = await leanExhaustiveTransitions(model, clk, maxBits: 14);
        // Each case compares every output and the entire next state. The
        // only cases ROHD leaves undefined are a state machine's unused
        // encoding, under each of its input combinations.
        expect(model.skippedTransitions, _undefined[name] ?? 0);
        expect(model.recordedTransitions, greaterThanOrEqualTo(24));
        await expectLeanProofs(model, guards, suffix: 'Transitions');
        await expectReachableTransitionsInSystemVerilog(model, design);
      }, timeout: const Timeout.factor(4));
    });

    test('a register sampling on the falling edge', () async {
      Future<LeanModel> fallingEdgeDut(Logic clk) =>
          _dut('FallingEdge', clk, {'reset': 1, 'd': 2}, (i) {
            final q = Logic(name: 'q', width: 2);
            Sequential.multi([], [q < i['d']],
                negedgeTriggers: [i['clk']!], reset: i['reset']);
            return {'q': q};
          });
      final clk = SimpleClockGenerator(10).clk;
      final model = await fallingEdgeDut(clk);
      final guards =
          await leanExhaustiveTransitions(model, clk, fallingEdge: true);
      expect(model.skippedTransitions, 0);
      await expectLeanProofs(model, guards, suffix: 'Transitions');
      final (replayed, replayedClk) =
          await expectReachableTransitionsInSystemVerilog(model, fallingEdgeDut,
              fallingEdge: true);
      // The same vectors applied around the other edge do not agree. The
      // mismatches the simulator reports are expected, so they are not
      // printed and the files it keeps for a failure are removed.
      final reported = StringBuffer();
      runZoned(
          () => expect(
              () => expectSystemVerilogAgrees(replayed, clk: replayedClk),
              throwsA(isA<TestFailure>())),
          zoneSpecification: ZoneSpecification(
              print: (_, __, ___, line) => reported.writeln(line)));
      final kept = RegExp(r'tmp_test/tmp_test(-?\d+)\.sv')
          .firstMatch(reported.toString());
      expect(kept, isNotNull, reason: 'No mismatch was reported.');
      for (final file in ['tmp_test${kept![1]}.sv', 'tmp_out${kept[1]}']) {
        File('tmp_test/$file').deleteSync();
      }
    });
  });

  test('a counter around an asynchronously reset child is proved to count',
      () async {
    final model = await leanModelOf(_AsyncCounter(Logic(name: 'clk'),
        Logic(name: 'reset'), Logic(name: 'load'), Logic(name: 'd', width: 2)));
    final t = model.topName;
    await expectLeanProofs(model, '''
/-- The reset shows at once, whatever the state and the other inputs. -/
theorem ${t}_reset (s : $t.State) (clk load : BitVec 1) (d : BitVec 2) :
    ($t.out s clk 1#1 load d).count = 1#2 := by
  ${model.bvDecideTactic()}

/-- Otherwise the count is loaded or advances by one each cycle. -/
theorem ${t}_next (s : $t.State) (clk reset load c1 l1 : BitVec 1)
    (d d1 : BitVec 2) :
    ($t.out ($t.step s clk reset load d) c1 0#1 l1 d1).count
      = if reset = 1#1 then 1#2 else if load = 1#1 then d
        else ($t.out s clk 0#1 load d).count + 1#2 := by
  ${model.bvDecideTactic()}
''');
  });

  test('a state too large for decidable equality is modeled', () async {
    // Nothing that holds such a state can have equality derived either.
    final module = _AroundMany(Logic(), Logic(width: 2));
    await module.build();
    final model = LeanModel(module);
    final child = model.definitions.first.inner;
    expect(child,
        contains('structure ${model.definitions.first.name}.State where'));
    expect(
        RegExp(r'\.Cycle where[^@]*?deriving Repr\n').hasMatch(child), isTrue);
    final t = model.topName;
    await expectLeanProofs(model, '''
theorem ${t}_holds (s : $t.State) (clk : BitVec 1) (d : BitVec 2) :
    ($t.step s clk d).many.held_0 = d := by
  ${model.bvDecideTactic()}
''');
  });

  test('a model that takes a different transition is rejected', () async {
    Future<(LeanModel, Logic)> dut({required bool useEnable}) async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await _dut(
          'Teeth',
          clk,
          {'reset': 1, 'en': 1, 'd': 2},
          (i) => {
                'q': flop(i['clk']!, i['d']!,
                    en: useEnable ? i['en'] : null, reset: i['reset'])
              });
      return (model, clk);
    }

    final (enabled, clk) = await dut(useEnable: true);
    final reference = await leanExhaustiveTransitions(enabled, clk);
    await Simulator.reset();
    final (ungated, _) = await dut(useEnable: false);
    await (LeanChecks()..add(ungated, reference, suffix: 'Transitions'))
        .expectRejected('did not evaluate to `true`');
  });

  test('a synchronous model of an asynchronous reset is rejected', () async {
    Future<(LeanModel, Logic)> dut({required bool asyncReset}) async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await _dut(
          'AsyncTeeth',
          clk,
          {'reset': 1, 'd': 2},
          (i) => {
                'q': flop(i['clk']!, i['d']!,
                    reset: i['reset'], asyncReset: asyncReset)
              });
      return (model, clk);
    }

    // The two agree on every next state and differ only in what is visible
    // while the reset is asserted, before the clock edge.
    final (asynchronous, clk) = await dut(asyncReset: true);
    final reference = await leanExhaustiveTransitions(asynchronous, clk);
    await Simulator.reset();
    final (synchronous, _) = await dut(asyncReset: false);
    await (LeanChecks()..add(synchronous, reference, suffix: 'Transitions'))
        .expectRejected('did not evaluate to `true`');
  });
}
