// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_four_state_test.dart
// Four-state Lean models: their agreement with a SystemVerilog simulation of
// the SystemVerilog ROHD generates for every 0, 1, X, and Z input, their
// agreement with the two-state models on known inputs, and the places where
// ROHD's own simulator differs.
//
// 2026 November 25
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Lean checks take minutes when nothing has been checked before.
@TestOn('vm')
@Timeout(Duration(minutes: 20))
library;

import 'dart:math';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

extension on Map<String, Logic> {
  Logic get a => this['a']!;
  Logic get b => this['b']!;
  Logic get c => this['c']!;
  Logic get d => this['d']!;
  Logic get s => this['s']!;
  Logic get k => this['k']!;
  Logic get clk => this['clk']!;
  Logic get reset => this['reset']!;
  Logic get en => this['en']!;
}

/// A combinational design small enough to simulate on every four-state
/// input.
class _Design {
  final Map<String, int> widths;
  final LeanDutBuilder build;

  /// For each output on which ROHD's simulator differs from the
  /// SystemVerilog standard, on how many of the inputs it does.
  final Map<String, int> rohdDiffers;

  /// For each output that is the two-state one only under a condition on
  /// known inputs: that condition as a hypothesis `h`, and a fact following
  /// from it that the proof needs.
  final Map<String, (String, String)> assuming;

  /// Where Icarus Verilog departs from the standard: the outputs the
  /// standard specifies, given the inputs and the simulated outputs.
  final Map<String, LogicValue> Function(
          Map<String, LogicValue> inputs, Map<String, LogicValue> simulated)?
      standard;

  /// On how many inputs [standard] changes each output.
  final Map<String, int> icarusDiffers;

  /// Whether the design also has a two-state model.
  final bool twoState;

  const _Design(this.widths, this.build,
      {this.rohdDiffers = const {},
      this.assuming = const {},
      this.standard,
      this.icarusDiffers = const {},
      this.twoState = true});
}

/// The conditional operator with an unknown condition yields `X` wherever
/// its alternatives are not the same known value. Icarus Verilog 12 (and
/// ROHD) instead keep a `Z` on which both alternatives agree.
Map<String, LogicValue> _mergeOfZ(
    Map<String, LogicValue> inputs, Map<String, LogicValue> simulated) {
  if (inputs['c']!.isValid) {
    return simulated;
  }
  final a = inputs['a']!;
  final b = inputs['b']!;
  return {
    'y': LogicValue.ofIterable([
      for (var bit = 0; bit < a.width; bit++)
        if (a[bit] == LogicValue.z && b[bit] == LogicValue.z)
          LogicValue.x
        else
          simulated['y']![bit]
    ])
  };
}

Const _constant(String bits) => Const(LogicValue.ofString(bits));

final Map<String, _Design> _gates = {
  'Bitwise': _Design(
      {'a': 2, 'b': 2},
      (i) => {
            'inverted': ~i.a,
            'conjunction': i.a & i.b,
            'disjunction': i.a | i.b,
            'exclusive': i.a ^ i.b,
          }),
  'Reduce': _Design(
      {'a': 3},
      (i) => {
            'all': i.a.and(),
            'any': i.a.or(),
            'parity': i.a.xor(),
          }),
  'Arithmetic': _Design({'a': 2, 'b': 2}, (i) {
    final add = Add(i.a, i.b);
    return {
      'sum': add.sum,
      'carry': add.carry,
      'difference': i.a - i.b,
      'product': i.a * i.b,
      'quotient': i.a / i.b,
      'remainder': i.a % i.b,
      'power': i.a.pow(i.b),
    };
  }, assuming: {
    'quotient': ('(h : b ≠ 0#2)', 'bne_iff_ne.mpr h'),
    'remainder': ('(h : b ≠ 0#2)', 'bne_iff_ne.mpr h'),
  }),
  'Compare': _Design(
      {'a': 2, 'b': 2},
      (i) => {
            'eq': i.a.eq(i.b),
            'neq': i.a.neq(i.b),
            'lt': i.a.lt(i.b),
            'lte': i.a.lte(i.b),
            'gt': i.a.gt(i.b),
            'gte': i.a.gte(i.b),
          },
      // ROHD reports X whenever a bit is unknown, even when a pair of known
      // bits already differs.
      rohdDiffers: {'eq': 48, 'neq': 48}),
  'Shift': _Design(
      {'a': 3, 's': 2},
      (i) => {
            'left': i.a << i.s,
            'right': i.a >>> i.s,
            'arithmetic': i.a >> i.s,
          },
      // ROHD fills with X where the sign bit is Z.
      rohdDiffers: {'arithmetic': 48}),
  'ShiftConstant': _Design(
      {'a': 3},
      (i) => {
            for (final amount in [0, 1, 2, 4]) ...{
              'left$amount': i.a << amount,
              'right$amount': i.a >>> amount,
              'arithmetic$amount': i.a >> amount,
            }
          },
      rohdDiffers: {'arithmetic1': 16, 'arithmetic2': 16, 'arithmetic4': 16}),
  'Mux': _Design({'c': 1, 'a': 2, 'b': 2}, (i) => {'y': mux(i.c, i.a, i.b)},
      standard: _mergeOfZ, icarusDiffers: {'y': 62}, rohdDiffers: {'y': 62}),
  'Wiring': _Design(
      {'a': 3, 'b': 1, 's': 2},
      (i) => {
            'slice': i.a.getRange(0, 2),
            'reversed': i.a.reversed,
            'joined': [i.a, i.b].concat(),
            'replicated': i.b.replicate(3),
            'indexed': i.a[i.s],
            'zero': i.b.zeroExtend(3),
            'sign': i.a.signExtend(5),
            'passed': Passthrough(i.a).out,
          },
      assuming: {
        'indexed': ('(h : s.toNat < 3)', 'LV.index_ofBV _ _ h'),
      }),
  'Constants': _Design(
      {'a': 2},
      (i) => {
            'masked': i.a & _constant('1x'),
            'forced': i.a | _constant('z0'),
            'selected': mux(i.a[0], _constant('1x'), i.a),
            'offset': i.a + _constant('x1'),
            'same': i.a.eq(_constant('1x')),
          },
      rohdDiffers: {'same': 4},
      twoState: false),
};

final Map<String, _Design> _conditionals = {
  'If': _Design({'c': 1, 'd': 1, 'a': 1, 'b': 1}, (i) {
    final plain = Logic(name: 'plain');
    final defaulted = Logic(name: 'defaulted');
    final chained = Logic(name: 'chained', width: 2);
    final nested = Logic(name: 'nested');
    Combinational([
      If(i.c, then: [plain < i.a], orElse: [plain < i.b]),
      defaulted < i.b,
      If(i.c, then: [defaulted < i.a]),
      If.block([
        Iff(i.c, [chained < 1]),
        ElseIf(i.d, [chained < 2]),
        Else([
          chained < [i.a, i.b].concat()
        ]),
      ]),
      If(i.c, then: [
        If(i.d, then: [nested < i.a], orElse: [nested < i.b]),
      ], orElse: [
        nested < ~i.a,
      ]),
    ]);
    return {
      'plain': plain,
      'defaulted': defaulted,
      'chained': chained,
      'nested': nested,
    };
  },
      // ROHD drives X on everything an `If` assigns when a condition it
      // reaches is unknown; SystemVerilog takes the else branch. They agree
      // only where that branch gives X anyway.
      rohdDiffers: {
        'plain': 96,
        'defaulted': 96,
        'chained': 152,
        'nested': 88
      }),
  'Case': _Design({'s': 2, 'k': 2, 'a': 1}, (i) {
    final constant = Logic(name: 'constant', width: 2);
    final signal = Logic(name: 'signal', width: 2);
    Combinational([
      Case(i.s, [
        CaseItem(Const(0, width: 2), [constant < 1]),
        CaseItem(Const(1, width: 2), [constant < 2]),
      ], defaultItem: [
        constant < [Const(1), i.a].concat(),
      ]),
      signal < 0,
      Case(i.s, [
        CaseItem(i.k, [signal < 3]),
        CaseItem(Const(2, width: 2), [signal < 1]),
      ]),
    ]);
    return {'constant': constant, 'signal': signal};
  },
      // ROHD drives X when the selector, or an item it reaches, has an
      // unknown bit; SystemVerilog compares all four states exactly.
      rohdDiffers: {'constant': 768, 'signal': 960}),
  'CaseZ': _Design({'s': 2}, (i) {
    final y = Logic(name: 'y', width: 2);
    Combinational([
      CaseZ(i.s, [
        CaseItem(_constant('1z'), [y < 1]),
        CaseItem(_constant('01'), [y < 2]),
      ], defaultItem: [
        y < 3
      ]),
    ]);
    return {'y': y};
  }, rohdDiffers: {'y': 12}),
};

enum LeanFourFsmState { idle, busy, done }

/// A two-field structure.
class _Bits extends LogicStructure {
  _Bits({String? name})
      : super([Logic(name: 'lo'), Logic(name: 'hi')], name: name ?? 'bits');

  @override
  _Bits clone({String? name}) => _Bits(name: name);
}

/// A structure held in a typed flip-flop, selected by a typed multiplexer,
/// and assigned as a whole inside a conditional block.
class _StructuredState extends Module {
  _StructuredState(Logic clk, Logic reset, Logic sel, _Bits p)
      : super(definitionName: 'LeanFour_StructuredState', name: 'structured') {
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
      : super(definitionName: 'LeanFour_Stage') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    en = addInput('en', en);
    d = addInput('d', d, width: d.width);
    addOutput('q', width: d.width) <= flop(clk, d, en: en, reset: reset);
    addOutput('same') <= d.eq(q);
  }
}

/// A sequential design, simulated under seeded four-state stimulus.
class _Clocked {
  final Map<String, int> widths;
  final LeanDutBuilder build;

  /// Inputs that the stimulus keeps known.
  final Set<String> known;

  /// The number of cycles of the stimulus in which ROHD's simulator differs
  /// from the SystemVerilog standard on each output.
  final Map<String, int> rohdDiffers;

  /// Where Icarus Verilog departs from the standard: the outputs the
  /// standard specifies, given the inputs and the simulated outputs.
  final Map<String, LogicValue> Function(
          Map<String, LogicValue> inputs, Map<String, LogicValue> simulated)?
      standard;

  /// In how many cycles [standard] changes each output.
  final Map<String, int> icarusDiffers;

  const _Clocked(this.widths, this.build,
      {required this.rohdDiffers,
      this.known = const {},
      this.standard,
      this.icarusDiffers = const {}});
}

Map<String, Logic> _registers(Map<String, Logic> i) {
  final block = Logic(name: 'block', width: 2);
  final selected = Logic(name: 'selected', width: 2);
  Sequential(
      i.clk,
      [
        If(i.en, then: [block < i.d], orElse: [block < block + 1]),
        Case(i.d, [
          CaseItem(Const(0, width: 2), [selected < 1]),
          CaseItem(Const(1, width: 2), [selected < 2]),
        ]),
      ],
      reset: i.reset,
      resetValues: {block: 3});
  return {
    'plain': flop(i.clk, i.d),
    'enabled': flop(i.clk, i.d, en: i.en),
    'cleared': flop(i.clk, i.d, reset: i.reset),
    'preset': flop(i.clk, i.d, reset: i.reset, resetValue: 2),
    'full': flop(i.clk, i.d, en: i.en, reset: i.reset, resetValue: 1),
    'block': block,
    'selected': selected,
  };
}

const _registerWidths = {'clk': 1, 'reset': 1, 'en': 1, 'd': 2};

final Map<String, _Clocked> _sequential = {
  // ROHD drives X into a register whose enable or reset is unknown, where
  // SystemVerilog holds or loads; and a ROHD register that has never been
  // clocked reads Z, not X, which is all that differs for `plain`.
  'Registers': const _Clocked(_registerWidths, _registers, rohdDiffers: {
    'plain': 1,
    'selected': 178,
    'enabled': 150,
    'cleared': 96,
    'preset': 96,
    'full': 152,
    'block': 123,
  }),
  'Hierarchy': _Clocked(_registerWidths, (i) {
    final first = _Stage(i.clk, i.reset, i.en, i.d, name: 'first');
    final second = _Stage(i.clk, i.reset, ~first.same, first.q, name: 'second');
    return {'q': second.q, 'settled': first.same & second.same};
  }, rohdDiffers: {'q': 201, 'settled': 166}),
  'Structured': _Clocked({'clk': 1, 'reset': 1, 'en': 1, 'd': 2}, (i) {
    final p = _Bits(name: 'p')..gets(i.d);
    final child = _StructuredState(i.clk, i.reset, i.en, p);
    return {
      for (final name in ['registered', 'chosen', 'assigned'])
        name: child.output(name)
    };
  },
      // `chosen` is a conditional operator selected by `en`: when that is
      // unknown no bit of the result is Z (see [_mergeOfZ]).
      standard: (inputs, simulated) => {
            ...simulated,
            if (!inputs['en']!.isValid)
              'chosen': LogicValue.ofIterable([
                for (var bit = 0; bit < 2; bit++)
                  if (simulated['chosen']![bit] == LogicValue.z)
                    LogicValue.x
                  else
                    simulated['chosen']![bit]
              ]),
          },
      icarusDiffers: {'chosen': 3},
      rohdDiffers: {'registered': 96, 'chosen': 43, 'assigned': 144}),
  'Fsm': _Clocked({'clk': 1, 'reset': 1, 'en': 1, 'd': 2}, (i) {
    final active = Logic(name: 'active');
    final finished = Logic(name: 'finished');
    final fsm = FiniteStateMachine<LeanFourFsmState>(
        i.clk, i.reset, LeanFourFsmState.idle, [
      State(LeanFourFsmState.idle, events: {
        i.en: LeanFourFsmState.busy,
      }, actions: [
        active < 0,
        finished < 0,
      ]),
      State(LeanFourFsmState.busy, events: {
        i.d[0]: LeanFourFsmState.done,
      }, actions: [
        active < 1,
        finished < 0,
      ]),
      State(LeanFourFsmState.done, events: {
        Const(1): LeanFourFsmState.idle,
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
  },
      // ROHD's state machine becomes X once a condition it tests is unknown.
      rohdDiffers: {'active': 175, 'finished': 175, 'state': 173}),
  // An asynchronous reset is modeled only while it is known.
  'AsyncReset': _Clocked({'clk': 1, 'reset': 1, 'd': 2}, (i) {
    final block = Logic(name: 'block', width: 2);
    Sequential(i.clk, [block < i.d],
        reset: i.reset, asyncReset: true, resetValues: {block: 2});
    return {
      'flopped': flop(i.clk, i.d, reset: i.reset, asyncReset: true),
      'block': block,
      'sum': block + 1,
    };
  }, known: {'reset'}, rohdDiffers: {}),
};

/// Seeded four-state stimulus: each bit is known three times in four.
List<Map<String, LogicValue>> _stimulus(Map<String, int> widths, int cycles,
    {Set<String> known = const {}, int seed = 1}) {
  final rng = Random(seed);
  LogicValue bit(String name) =>
      switch (rng.nextInt(known.contains(name) ? 2 : 8)) {
        0 || 2 || 4 => LogicValue.zero,
        1 || 3 || 5 => LogicValue.one,
        6 => LogicValue.x,
        _ => LogicValue.z,
      };
  return [
    for (var cycle = 0; cycle < cycles; cycle++)
      {
        for (final e in widths.entries)
          e.key: LogicValue.ofIterable(
              [for (var b = 0; b < e.value; b++) bit(e.key)])
      }
  ];
}

void main() {
  tearDownAll(closeLeanSession);

  final modeled = <String>{};

  tearDown(() async {
    await Simulator.reset();
  });

  /// Counts, for each output, the entries on which ROHD's value [rohd]
  /// differs from the [standard] one, and fails if ROHD ever reports a known
  /// bit that the standard contradicts.
  Map<String, int> differences(List<Map<String, LogicValue>> rohd,
      List<Map<String, LogicValue>> standard) {
    final differs = <String, int>{};
    final contradictions = <String>[];
    for (final (index, expected) in standard.indexed) {
      expected.forEach((port, value) {
        final actual = rohd[index][port]!;
        if (actual != value) {
          differs[port] = (differs[port] ?? 0) + 1;
        }
        for (var bit = 0; bit < value.width; bit++) {
          if (actual[bit].isValid && actual[bit] != value[bit]) {
            contradictions.add('$port at $index: ROHD $actual, not $value');
          }
        }
      });
    }
    // ROHD only ever differs by knowing less.
    expect(contradictions, isEmpty);
    return differs;
  }

  /// [standard], counting in [corrected] how often it changes each output.
  Map<String, LogicValue> Function(
      Map<String, LogicValue>, Map<String, LogicValue>)? counting(
          Map<String, LogicValue> Function(
                  Map<String, LogicValue>, Map<String, LogicValue>)?
              standard,
          Map<String, int> corrected) =>
      standard == null
          ? null
          : (inputs, simulated) {
              final specified = standard(inputs, simulated);
              for (final port in specified.keys) {
                if (specified[port] != simulated[port]) {
                  corrected[port] = (corrected[port] ?? 0) + 1;
                }
              }
              return specified;
            };

  /// Checks [design]: the four-state model against the SystemVerilog
  /// simulation on every input, against the two-state model on known
  /// inputs, and ROHD's simulator against the SystemVerilog standard.
  Future<void> check(String name, _Design design) async {
    final dut = LeanTestDut(
        'LeanFour_$name',
        {
          for (final e in design.widths.entries)
            e.key: Logic(name: e.key, width: e.value)
        },
        design.build);
    await dut.build();
    for (final sub in dut.subModules) {
      leanGateClasses.forEach((gateClass, matches) {
        if (matches(sub)) {
          modeled.add(gateClass);
        }
      });
    }
    final model = LeanModel(dut, synthesizer: LeanSynthesizer(fourState: true));
    final stimulus = fourStateAssignments(design.widths);
    final corrected = <String, int>{};
    final guards = leanFourStateGuards(model, stimulus,
        standard: counting(design.standard, corrected));
    if (guards == null) {
      return;
    }
    expect(corrected, design.icarusDiffers,
        reason: 'Where Icarus Verilog differs from the standard on $name.');

    void compareWithRohd() {
      final rohd = [
        for (final inputs in stimulus)
          () {
            inputs.forEach((port, value) {
              dut.input(port).srcConnection!.put(value);
            });
            return {for (final o in dut.outputs.entries) o.key: o.value.value};
          }()
      ];
      expect(differences(rohd, [for (final v in model.vectors) v.outputs]),
          design.rohdDiffers,
          reason: 'Where ROHD differs from the standard on $name.');
    }

    final checks = LeanChecks();
    if (!design.twoState) {
      checks.add(model, guards);
      await checks.run();
      compareWithRohd();
      return;
    }
    final twoState = LeanModel(dut);
    final binders = [
      for (final e in design.widths.entries) '(${e.key} : BitVec ${e.value})'
    ].join(' ');
    final known = design.widths.keys.map((k) => ' (LV.ofBV $k)').join();
    final plain = design.widths.keys.map((k) => ' $k').join();
    final t = model.topName;
    final t2 = twoState.topName;
    final theorems = StringBuffer();
    for (final output in dut.outputs.keys) {
      final (hypothesis, fact) = design.assuming[output] ?? ('', '');
      final using = [
        t,
        t2,
        if (hypothesis.isNotEmpty) ...['h', fact]
      ];
      theorems.writeln('''
/-- On known inputs `$output` is known and is the two-state result. -/
theorem ${t}_${output}_known $binders $hypothesis :
    ($t$known).$output = LV.ofBV ($t2$plain).$output := by
  first
    | (simp [${using.join(', ')}]; done)
    | (simp [${[...model.unfoldNames, ...twoState.unfoldNames].join(', ')}]
        <;> bv_decide)
''');
    }
    checks.add(model, '$guards\n$theorems', others: [twoState]);
    await checks.run();
    compareWithRohd();
  }

  group('four-state gates match SystemVerilog on every input', () {
    _gates.forEach((name, design) {
      test(name, () => check(name, design));
    });

    test('and between them use every ROHD gate class', () {
      if (modeled.isEmpty) {
        markTestSkipped('Run the whole group to check gate coverage.');
        return;
      }
      expect(modeled, unorderedEquals(leanGateClasses.keys));
    });
  });

  group('four-state conditionals match SystemVerilog on every input', () {
    _conditionals.forEach((name, design) {
      test(name, () => check(name, design));
    });
  });

  group('four-state registers match SystemVerilog cycle by cycle', () {
    _sequential.forEach((name, design) {
      test(name, () async {
        final clk = SimpleClockGenerator(10).clk;
        final dut = LeanTestDut(
            'LeanFour_$name',
            {
              for (final e in design.widths.entries)
                e.key: e.key == 'clk' ? clk : Logic(name: e.key, width: e.value)
            },
            design.build);
        await dut.build();
        final model =
            LeanModel(dut, synthesizer: LeanSynthesizer(fourState: true));
        final stimulus = _stimulus({...design.widths}..remove('clk'), 400,
            known: design.known);
        final corrected = <String, int>{};
        final guards = leanFourStateGuards(model, stimulus,
            clock: 'clk', standard: counting(design.standard, corrected));
        if (guards == null) {
          return;
        }
        await expectLeanProofs(model, guards);
        expect(corrected, design.icarusDiffers,
            reason: 'Where Icarus Verilog differs from the standard on '
                '$name.');
        final rohd = await rohdFourStateTrace(dut, clk, stimulus);
        expect(differences(rohd, [for (final v in model.vectors) v.outputs]),
            design.rohdDiffers,
            reason: 'Where ROHD differs from the standard on $name.');
      });
    });
  });

  test('unknown register controls follow the SystemVerilog rules', () async {
    final model = await leanDutModel(
        'LeanFour_Registers', _registerWidths, _registers,
        synthesizer: LeanSynthesizer(fourState: true));
    final t = model.topName;
    const inputs = '(clk reset en : LV 1) (d : LV 2)';
    await expectLeanProofs(
        model,
        '''
/-- A known reset leaves nothing unknown in the registers it resets,
whatever they held and whatever the other inputs are. -/
theorem ${t}_reset (s : $t.State) (clk en : LV 1) (d : LV 2) :
    ($t.step s clk (LV.ofBV 1#1) en d).cleared = LV.ofBV 0#2 ∧
    ($t.step s clk (LV.ofBV 1#1) en d).preset = LV.ofBV 2#2 ∧
    ($t.step s clk (LV.ofBV 1#1) en d).full = LV.ofBV 1#2 ∧
    ($t.step s clk (LV.ofBV 1#1) en d).block = LV.ofBV 3#2 := by
  ${model.bvDecideTactic()}

/-- An unknown reset does not reset: the register loads its data. -/
theorem ${t}_unknown_reset (s : $t.State) $inputs (h : reset.inv = 1#1) :
    ($t.step s clk reset en d).cleared = d := by
  ${model.bvDecideTactic()}

/-- An unknown enable does not enable: the register holds. -/
theorem ${t}_unknown_enable (s : $t.State) $inputs (h : en.inv = 1#1) :
    ($t.step s clk reset en d).enabled = s.enabled := by
  ${model.bvDecideTactic()}

/-- Registers are unknown until something is loaded. -/
theorem ${t}_initial $inputs :
    ($t.out $t.init clk reset en d).plain = LV.allX 2 := by
  ${model.bvDecideTactic(specifications: ['$t.init'])}
''',
        suffix: 'Rules');
  });

  test('a four-state model is the same definition at every width', () async {
    Future<LeanModel> at(int width) =>
        leanDutModel('LeanFour_AnyWidth', {'c': 1, 'a': width, 'b': width},
            (i) {
          final y = Logic(name: 'y', width: width);
          Combinational([
            If(i.c, then: [y < i.a + i.b], orElse: [y < i.a & ~i.b]),
          ]);
          return {'y': y, 'less': i.a.lt(i.b)};
        }, synthesizer: LeanSynthesizer(fourState: true, genericWidths: true));
    final model = await at(2);
    final t = model.topName;
    expect(model.topDefinition.widthParameters, ['w_a']);
    expect((await at(64)).topDefinition.contentHash,
        model.topDefinition.contentHash);
    final guards = leanFourStateGuards(
        model, fourStateAssignments({'c': 1, 'a': 2, 'b': 2}));
    if (guards == null) {
      return;
    }
    await expectLeanProofs(model, '''
$guards
/-- For every width: known inputs give the two-state result. -/
theorem ${t}_known {w : Nat} (c : BitVec 1) (a b : BitVec w) :
    ($t (LV.ofBV c) (LV.ofBV a) (LV.ofBV b)).y
      = LV.ofBV (if c = 1#1 then a + b else a &&& ~~~b) ∧
    ($t (LV.ofBV c) (LV.ofBV a) (LV.ofBV b)).less
      = LV.ofBV (BitVec.ofBool (BitVec.ult a b)) := by
  simp [$t]

/-- For every width: an unknown condition selects the else branch. -/
theorem ${t}_unknown {w : Nat} (c : LV 1) (a b : LV w) (h : c.inv = 1#1) :
    ($t c a b).y = LV.and a (LV.not b) := by
  simp [$t, LV.isTrue, h]

${model.kernelCheckedAudit('${t}_known')}
''');
  });

  test("ROHD's results for an unknown condition are rejected", () async {
    // The model follows SystemVerilog, so it cannot also reproduce ROHD's
    // simulator where the two differ.
    final dut = LeanTestDut('LeanFour_Teeth', {
      for (final name in ['c', 'a', 'b']) name: Logic(name: name)
    }, (i) {
      final y = Logic(name: 'y');
      Combinational([
        If(i.c, then: [y < i.a], orElse: [y < i.b])
      ]);
      return {'y': y};
    });
    await dut.build();
    final model = LeanModel(dut, synthesizer: LeanSynthesizer(fourState: true));
    for (final inputs in fourStateAssignments({'c': 1, 'a': 1, 'b': 1})) {
      inputs.forEach((port, value) {
        dut.input(port).srcConnection!.put(value);
      });
      model.addVector(inputs, {'y': dut.output('y').value});
    }
    await (LeanChecks()..add(model, model.vectorGuards()))
        .expectRejected('did not evaluate to `true`');
  });
}
