// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_gates_test.dart
// Every ROHD gate: its Lean model is co-simulated against ROHD's own
// evaluation and the generated SystemVerilog, and proved to have its
// elementary meaning. Gates that are the same operation at every width are
// modeled once, with a symbolic width, and proved for all widths.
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

extension on Map<String, Logic> {
  Logic get a => this['a']!;
  Logic get b => this['b']!;
  Logic get c => this['c']!;
  Logic get i => this['i']!;
  Logic get s => this['s']!;
  Logic get u => this['u']!;
}

/// The statement and proof of a theorem about one output, given the applied
/// model term (for example `(LeanGate_Binary a b)`). The text follows the
/// theorem's name and the module's input binders; `«bv»` stands for the
/// tactic that unfolds the model and runs `bv_decide`, and `«model»` for the
/// model's name.
typedef _Theorem = String Function(String x);

/// When ROHD leaves an output undefined (`X`), given the input values.
typedef _Undefined = Map<String, bool Function(Map<String, BigInt> inputs)>;

/// One built width of a width-uniform module and how to compare it with
/// ROHD: exhaustively, or on boundary values and `samples` random vectors
/// with the inputs in `values` restricted to those values.
typedef _Instance = ({
  Map<String, int> widths,
  int? samples,
  Map<String, List<BigInt>> values
});

_Instance _exhaustive(Map<String, int> widths) =>
    (widths: widths, samples: null, values: const {});

_Instance _sampled(Map<String, int> widths, int samples,
        {Map<String, List<BigInt>> values = const {}}) =>
    (widths: widths, samples: samples, values: values);

/// Theorems for the width-uniform one-input gates; [w] is the operand width
/// as a Lean term.
Map<String, _Theorem> _unaryTheorems(String w) => {
      'inverted': (x) => '(i : Nat) (h : i < $w) :\n'
          '    $x.inverted.getLsbD i = !a.getLsbD i := Spec.not_bit a h',
      'all': (x) => ': $x.all = 1#1 ↔ ∀ i, i < $w → a.getLsbD i = true :=\n'
          '  Spec.andReduce_iff a',
      'any': (x) => ': $x.any = 1#1 ↔ ∃ i, a.getLsbD i = true :=\n'
          '  Spec.orReduce_iff a',
    };

/// The theorem for XOR reduction, whose model is written out bit by bit and
/// so differs at each width.
Map<String, _Theorem> _parityTheorems() => {
      'parity': (x) => ': $x.parity = BitVec.ofBool (Spec.parity a) := by\n'
          '  first\n'
          '    | rfl\n'
          '    | (simp only [«model», Spec.parity, List.range,'
          ' List.range.loop,\n'
          '        List.foldl, Bool.false_xor]; done)\n'
          '    | (simp [Spec.parity, List.range, List.range.loop] <;> «bv»)',
    };

/// Theorems for the width-uniform two-input gates.
Map<String, _Theorem> _binaryTheorems(String w) => {
      'conjunction': (x) => '(i : Nat) :\n'
          '    $x.conjunction.getLsbD i = (a.getLsbD i && b.getLsbD i) :=\n'
          '  Spec.and_bit a b i',
      'disjunction': (x) => '(i : Nat) :\n'
          '    $x.disjunction.getLsbD i = (a.getLsbD i || b.getLsbD i) :=\n'
          '  Spec.or_bit a b i',
      'exclusive': (x) => '(i : Nat) :\n'
          '    $x.exclusive.getLsbD i = (a.getLsbD i ^^ b.getLsbD i) :=\n'
          '  Spec.xor_bit a b i',
      'sum': (x) => ': $x.sum.toNat = (a.toNat + b.toNat) % 2 ^ $w :=\n'
          '  Spec.add_toNat a b',
      'carry': (x) => ': $x.carry = 1#1 ↔ 2 ^ $w ≤ a.toNat + b.toNat :=\n'
          '  Spec.carry_iff a b',
      'difference': (x) => ':\n    $x.difference.toNat'
          ' = (a.toNat + (2 ^ $w - b.toNat)) % 2 ^ $w :=\n'
          '  Spec.sub_toNat a b',
      'product': (x) => ': $x.product.toNat = a.toNat * b.toNat % 2 ^ $w :=\n'
          '  Spec.mul_toNat a b',
      'quotient': (x) => ': $x.quotient.toNat = a.toNat / b.toNat :=\n'
          '  Spec.div_toNat a b',
      'remainder': (x) => ': $x.remainder.toNat = a.toNat % b.toNat :=\n'
          '  Spec.mod_toNat a b',
      'eq': (x) => ': $x.eq = 1#1 ↔ a = b := Spec.eq_iff a b',
      'neq': (x) => ': $x.neq = 1#1 ↔ a ≠ b := Spec.ne_iff a b',
      'lt': (x) => ': $x.lt = 1#1 ↔ a.toNat < b.toNat := Spec.lt_iff a b',
      'lte': (x) => ': $x.lte = 1#1 ↔ a.toNat ≤ b.toNat := Spec.le_iff a b',
      'gt': (x) => ': $x.gt = 1#1 ↔ b.toNat < a.toNat := Spec.lt_iff b a',
      'gte': (x) => ': $x.gte = 1#1 ↔ b.toNat ≤ a.toNat := Spec.le_iff b a',
    };

Map<String, _Theorem> _powerTheorems(String w) => {
      'power': (x) => ': $x.power.toNat = a.toNat ^ b.toNat % 2 ^ $w :=\n'
          '  Spec.pow_toNat a b',
    };

Map<String, _Theorem> _shiftTheorems(String w) => {
      'left': (x) => ': $x.left.toNat = a.toNat * 2 ^ s.toNat % 2 ^ $w :=\n'
          '  Spec.shiftLeft_toNat a s',
      'right': (x) => ': $x.right.toNat = a.toNat / 2 ^ s.toNat :=\n'
          '  Spec.shiftRight_toNat a s',
      'arithmetic': (x) => ': $x.arithmetic.toInt = a.toInt >>> s.toNat :=\n'
          '  Spec.arithmeticShiftRight_toInt a s',
    };

Map<String, Logic> _unaryGates(Map<String, Logic> i) => {
      'inverted': ~i.a,
      'all': i.a.and(),
      'any': i.a.or(),
    };

Map<String, Logic> _parityGate(Map<String, Logic> i) => {'parity': i.a.xor()};

Map<String, Logic> _binaryGates(Map<String, Logic> i) {
  final add = Add(i.a, i.b);
  return {
    'conjunction': i.a & i.b,
    'disjunction': i.a | i.b,
    'exclusive': i.a ^ i.b,
    'sum': add.sum,
    'carry': add.carry,
    'difference': i.a - i.b,
    'product': i.a * i.b,
    'quotient': i.a / i.b,
    'remainder': i.a % i.b,
    'eq': i.a.eq(i.b),
    'neq': i.a.neq(i.b),
    'lt': i.a.lt(i.b),
    'lte': i.a.lte(i.b),
    'gt': i.a.gt(i.b),
    'gte': i.a.gte(i.b),
  };
}

Map<String, Logic> _powerGate(Map<String, Logic> i) => {'power': i.a.pow(i.b)};

Map<String, Logic> _shiftGates(Map<String, Logic> i) => {
      'left': LShift(i.a, i.s).out,
      'right': RShift(i.a, i.s).out,
      'arithmetic': ARShift(i.a, i.s).out,
    };

/// ROHD reports division and modulo by zero as `X`.
final _Undefined _divisionByZero = {
  'quotient': (inputs) => inputs['b'] == BigInt.zero,
  'remainder': (inputs) => inputs['b'] == BigInt.zero,
};

void main() {
  tearDownAll(closeLeanSession);

  final cosimulated = <String>{};
  final proved = <String>{};
  final groups =
      <String, List<({LeanModel model, String body, String suffix})>>{};
  // The distinct definitions produced for each width-uniform module.
  final definitions = <String, Set<String>>{};
  final undefinedMismatches = <String>[];

  /// Compares [model] with ROHD, exhaustively or (given [samples]) on
  /// boundary and random values, and returns the Lean checks. Records the
  /// gate classes simulated, and any output whose definedness in ROHD
  /// differs from [undefined].
  String cosimulate(LeanModel model, int? samples,
      Map<String, List<BigInt>> values, _Undefined undefined) {
    final guards = samples == null
        ? model.exhaustiveGuards()
        : model.sampledGuards(random: samples, values: values);
    for (final sub in model.top.subModules) {
      leanGateClasses.forEach((gateClass, matches) {
        if (matches(sub)) {
          cosimulated.add(gateClass);
        }
      });
    }
    for (final vector in model.vectors) {
      final inputs = vector.inputs.map((k, v) => MapEntry(k, v.toBigInt()));
      vector.outputs.forEach((output, value) {
        final expectUndefined = undefined[output]?.call(inputs) ?? false;
        if (value.isValid == expectUndefined) {
          undefinedMismatches
              .add('${model.topName}.$output = $value for $inputs');
        }
      });
    }
    return guards;
  }

  /// One theorem per output of [model] from [theorems], with [binders]
  /// declaring the inputs. Records the gate class driving each output.
  String theoremsFor(
      LeanModel model, String binders, Map<String, _Theorem> theorems) {
    final top = model.top;
    final applied = '(${[model.topName, ...top.inputs.keys].join(' ')})';
    final body = StringBuffer();
    for (final output in top.outputs.keys) {
      final theorem = theorems[output];
      expect(theorem, isNotNull,
          reason: 'Output $output of ${model.topName} has no theorem.');
      final statement = theorem!(applied)
          .replaceAll('«bv»', model.bvDecideTactic())
          .replaceAll('«huge»', 'simp [${model.topName}] <;> bv_decide')
          .replaceAll('«model»', model.topName);
      body.writeln('theorem ${model.topName}_$output $binders $statement\n');
      // The gate driving this output is the one the theorem specifies.
      var source = top.outputs[output]!.srcConnection;
      while (source != null && source.parentModule == top) {
        source = source.srcConnection;
      }
      final driver = source?.parentModule;
      if (driver != null) {
        leanGateClasses.forEach((gateClass, matches) {
          if (matches(driver)) {
            proved.add(gateClass);
          }
        });
      }
    }
    return body.toString();
  }

  /// Models a module at one concrete width and queues its checks: a
  /// comparison against ROHD and one theorem
  /// per output.
  Future<void> gate(String group, String name, Map<String, int> widths,
      LeanDutBuilder build, String binders, Map<String, _Theorem> theorems,
      {int? samples,
      Map<String, List<BigInt>> values = const {},
      _Undefined undefined = const {}}) async {
    final model = await leanDutModel('LeanGate_$name', widths, build);
    final body = cosimulate(model, samples, values, undefined) +
        theoremsFor(model, binders, theorems);
    groups
        .putIfAbsent(group, () => [])
        .add((model: model, body: body, suffix: 'Checks'));
  }

  /// Models a module whose gates are the same operation at every width,
  /// with a symbolic width, and queues its checks: each of [instances] must
  /// produce the same definition and is compared against ROHD, and
  /// [theorems], with [binders] quantifying over the width, are proved once.
  Future<void> uniform(String group, String name, LeanDutBuilder build,
      String binders, Map<String, _Theorem> theorems, List<_Instance> instances,
      {_Undefined undefined = const {}}) async {
    for (final (index, instance) in instances.indexed) {
      final model = await leanDutModel('LeanGate_$name', instance.widths, build,
          synthesizer: LeanSynthesizer(genericWidths: true));
      definitions
          .putIfAbsent(name, () => {})
          .add(model.topDefinition.contentHash);
      final checks = groups.putIfAbsent(group, () => []);
      if (index == 0) {
        checks.add((
          model: model,
          body: theoremsFor(model, binders, theorems),
          suffix: 'Theorems'
        ));
      }
      checks.add((
        model: model,
        body: cosimulate(model, instance.samples, instance.values, undefined),
        suffix: 'Cosim_W${instance.widths.values.join('x')}'
      ));
    }
  }

  /// Checks a group's models against Lean, then replays the same vectors
  /// through the SystemVerilog ROHD generates for each module.
  Future<void> runGroup(String group) async {
    final checks = LeanChecks();
    for (final check in groups[group]!) {
      checks.add(check.model, check.body,
          suffix: check.suffix, imports: const ['Rohd.Spec.Gates']);
    }
    await checks.run();
    final replayed = <LeanModel>{};
    for (final check in groups[group]!) {
      final model = check.model;
      if (model.vectors.isEmpty || !replayed.add(model)) {
        continue;
      }
      // Icarus Verilog 12 computes x / 1 as 0 for operands wider than 64
      // bits whose quotient needs more than 64 bits, so above that width the
      // quotient is not compared with Icarus. At 65 bits it is compared with
      // Verilator instead.
      final quotientWidth = model.top.outputs['quotient']?.width ?? 0;
      expectSystemVerilogAgrees(model,
          exclude: quotientWidth > 64 ? const {'quotient'} : const {});
      if (quotientWidth == 65) {
        expectVerilatorAgrees(model, only: const {'quotient'});
      }
    }
  }

  setUpAll(() async {
    // Widths 1, 2, and 4 are compared exhaustively. Widths either side of 64
    // bits, where ROHD's value arithmetic changes from native integers to
    // arbitrary-precision ones, are compared on boundary and random values.
    List<_Instance> widths(List<String> inputs,
            {int samples = 48, Map<String, List<BigInt>> values = const {}}) =>
        [
          for (final w in [1, 2, 4])
            _exhaustive({for (final input in inputs) input: w}),
          for (final w in [63, 64, 65, 128])
            _sampled({for (final input in inputs) input: w}, samples,
                values: values),
        ];

    await uniform('one-input', 'Unary', _unaryGates, '{w : Nat} (a : BitVec w)',
        _unaryTheorems('w'), widths(['a']));
    // The widths either side of 64 bits are where ROHD's value arithmetic
    // changes representation; a 64-bit value with its top bit set is among
    // the boundary operands simulated.
    for (final w in [1, 2, 4, 63, 64, 65, 128]) {
      await gate('one-input', 'Parity_W$w', {'a': w}, _parityGate,
          '(a : BitVec $w)', _parityTheorems(),
          samples: w > 4 ? 48 : null);
    }

    await uniform('two-input', 'Binary', _binaryGates,
        '{w : Nat} (a b : BitVec w)', _binaryTheorems('w'), widths(['a', 'b']),
        undefined: _divisionByZero);
    // Large exponents cannot be simulated, so above four bits only small
    // ones are sampled.
    await uniform(
        'two-input',
        'Power',
        _powerGate,
        '{w : Nat} (a b : BitVec w)',
        _powerTheorems('w'),
        widths(['a', 'b'],
            samples: 24,
            values: {
              'b': [0, 1, 2, 3, 7].map(BigInt.from).toList()
            }));

    // Shift amounts wider than needed exercise shifting past the width.
    await uniform('shift', 'Shift', _shiftGates,
        '{w m : Nat} (a : BitVec w) (s : BitVec m)', _shiftTheorems('w'), [
      for (final amountWidth in [1, 2, 3])
        _exhaustive({'a': 4, 's': amountWidth}),
      for (final w in [64, 65]) _sampled({'a': w, 's': 7}, 96),
      // An amount on a bus wider than any native integer, holding amounts
      // within the width, at its boundary, and far beyond it.
      for (final w in [40, 200])
        _sampled({'a': w, 's': 200}, 64,
            values: {
              's': [
                for (final amount in [0, 1, 30, w - 1, w, w + 1, 255])
                  BigInt.from(amount),
                for (final bit in [63, 64, 100, 199]) BigInt.one << bit,
                (BigInt.one << 200) - BigInt.one,
              ]
            }),
      _sampled({'a': 200, 's': 60}, 96),
    ]);
    // A constant amount far beyond the width, as ROHD's own tests use. The
    // amount fits in 200 bits but not in 40.
    for (final w in [40, 200]) {
      await gate(
          'shift',
          'ShiftHuge_W$w',
          {'a': w},
          (i) => {
                'left': i.a << (BigInt.one << 100),
                'right': i.a >>> (BigInt.one << 100),
                'arithmetic': i.a >> (BigInt.one << 100),
              },
          '(a : BitVec $w)',
          {
            // The amount does not fit in the 40-bit value's width. ROHD
            // limits it to the width, which clears the value, rather than
            // reducing it to its low bits, which would shift by nothing.
            'left': (x) => ': $x.left = 0#$w := by «huge»',
            'right': (x) => ': $x.right = 0#$w := by «huge»',
            'arithmetic': (x) => ': $x.arithmetic'
                ' = if a.msb then BitVec.allOnes $w else 0#$w := by «huge»',
          },
          samples: 64);
    }
    const amounts = [0, 1, 3, 4, 6];
    // ROHD replaces a shift by zero with its operand.
    String proof(int amount) =>
        amount == 0 ? 'by simp [LeanGate_ShiftConstant]' : 'by rfl';
    await uniform(
        'shift',
        'ShiftConstant',
        (i) => {
              for (final amount in amounts) ...{
                'left$amount': i.a << amount,
                'right$amount': i.a >>> amount,
                'arithmetic$amount': i.a >> amount,
              }
            },
        '{w : Nat} (a : BitVec w)',
        {
          for (final amount in amounts) ...{
            'left$amount': (x) =>
                ': $x.left$amount = a <<< $amount := ${proof(amount)}',
            'right$amount': (x) =>
                ': $x.right$amount = a >>> $amount := ${proof(amount)}',
            'arithmetic$amount': (x) => ': $x.arithmetic$amount'
                ' = a.sshiftRight $amount := ${proof(amount)}',
          }
        },
        [
          // Every amount is at most the width. Below that a left shift is
          // built with the amount limited to the width, which is a different
          // definition; it is checked on its own below.
          _exhaustive({'a': 6}),
          _exhaustive({'a': 8}),
          _sampled({'a': 65}, 96),
        ]);
    // Narrower than the largest amount: shifting by the width or more
    // clears a logical shift and fills an arithmetic one with the sign.
    await gate(
        'shift',
        'ShiftConstantNarrow_W4',
        {'a': 4},
        (i) => {
              for (final amount in const [4, 6]) ...{
                'left$amount': i.a << amount,
                'right$amount': i.a >>> amount,
                'arithmetic$amount': i.a >> amount,
              }
            },
        '(a : BitVec 4)',
        {
          for (final amount in const [4, 6]) ...{
            'left$amount': (x) => ': $x.left$amount = 0#4 := by «huge»',
            'right$amount': (x) => ': $x.right$amount = 0#4 := by «huge»',
            'arithmetic$amount': (x) => ': $x.arithmetic$amount'
                ' = if a.msb then BitVec.allOnes 4 else 0#4 := by «huge»',
          }
        });

    await uniform('selection', 'Mux', (i) => {'y': mux(i.c, i.a, i.b)},
        '{w : Nat} (c : BitVec 1) (a b : BitVec w)', {
      'y': (x) => ': $x.y = if c = 1#1 then a else b := by rfl'
    }, [
      _exhaustive({'c': 1, 'a': 1, 'b': 1}),
      _exhaustive({'c': 1, 'a': 3, 'b': 3}),
      _sampled({'c': 1, 'a': 65, 'b': 65}, 96),
    ]);
    // ROHD reports an index beyond the width as X; the model yields false.
    for (final (w, indexWidth, samples) in [
      (4, 2, null),
      (4, 3, null),
      (65, 7, 192)
    ]) {
      await gate(
          'selection',
          'Index_W${w}_I$indexWidth',
          {'a': w, 'i': indexWidth},
          (i) => {'y': i.a[i.i]},
          '(a : BitVec $w) (i : BitVec $indexWidth)',
          {'y': (x) => ': $x.y = BitVec.ofBool (a.getLsbD i.toNat) := by rfl'},
          samples: samples,
          undefined: {'y': (inputs) => inputs['i']! >= BigInt.from(w)});
    }
    String bits(String x, String field, int count, int Function(int) from) =>
        ': ${[
          for (var k = 0; k < count; k++)
            '$x.$field.getLsbD $k = a.getLsbD ${from(k)}'
        ].join(' ∧\n    ')} := by «bv»';
    await gate(
        'selection',
        'Wiring_W6',
        {'a': 6},
        (i) => {
              'bit0': i.a[0],
              'bit5': i.a[5],
              'last': i.a[-1],
              'low': i.a.getRange(0, 3),
              'high': i.a.slice(5, 2),
              'backward': i.a.slice(1, 4),
              'reversed': i.a.reversed,
              'replicated': i.a.getRange(0, 2).replicate(3),
              'zeroExtended': i.a.getRange(0, 3).zeroExtend(5),
              'signExtended': i.a.getRange(0, 3).signExtend(5),
            },
        '(a : BitVec 6)',
        {
          'bit0': (x) => bits(x, 'bit0', 1, (k) => 0),
          'bit5': (x) => bits(x, 'bit5', 1, (k) => 5),
          'last': (x) => bits(x, 'last', 1, (k) => 5),
          'low': (x) => '(i : Nat) : $x.low.getLsbD i'
              ' = (decide (i < 3) && a.getLsbD (0 + i)) :=\n'
              '  Spec.slice_bit a 0 3 i',
          'high': (x) => '(i : Nat) : $x.high.getLsbD i'
              ' = (decide (i < 4) && a.getLsbD (2 + i)) :=\n'
              '  Spec.slice_bit a 2 4 i',
          // A slice written high-to-low reverses the selected bits.
          'backward': (x) => bits(x, 'backward', 4, (k) => 4 - k),
          'reversed': (x) => bits(x, 'reversed', 6, (k) => 5 - k),
          'replicated': (x) => '(i : Nat) : $x.replicated.getLsbD i'
              " = (decide (i < 2 * 3) && (a.extractLsb' 0 2).getLsbD (i % 2))"
              " :=\n  Spec.replicate_bit (a.extractLsb' 0 2) 3 i",
          'zeroExtended': (x) => ': $x.zeroExtended'
              " = BitVec.setWidth 5 (a.extractLsb' 0 3) := by «bv»",
          'signExtended': (x) => ': $x.signExtended'
              " = BitVec.signExtend 5 (a.extractLsb' 0 3) := by «bv»",
        });
    // Wiring that straddles the 64-bit boundary.
    await gate(
        'selection',
        'Wiring_W128',
        {'a': 128, 'b': 30},
        (i) => {
              'bit64': i.a[64],
              'low': i.a.getRange(0, 64),
              'straddling': i.a.slice(70, 60),
              'replicated': i.a.getRange(60, 68).replicate(9),
              'zeroExtended': i.a.getRange(0, 63).zeroExtend(65),
              'signExtended': i.a.getRange(0, 63).signExtend(65),
              'concatenated': [i.a.getRange(30, 70), i.b].concat(),
            },
        '(a : BitVec 128) (b : BitVec 30)',
        {
          'bit64': (x) => ': $x.bit64.getLsbD 0 = a.getLsbD 64 := by «bv»',
          'low': (x) => '(i : Nat) : $x.low.getLsbD i'
              ' = (decide (i < 64) && a.getLsbD (0 + i)) :=\n'
              '  Spec.slice_bit a 0 64 i',
          'straddling': (x) => '(i : Nat) : $x.straddling.getLsbD i'
              ' = (decide (i < 11) && a.getLsbD (60 + i)) :=\n'
              '  Spec.slice_bit a 60 11 i',
          'replicated': (x) => '(i : Nat) : $x.replicated.getLsbD i'
              " = (decide (i < 8 * 9) && (a.extractLsb' 60 8).getLsbD (i % 8))"
              " :=\n  Spec.replicate_bit (a.extractLsb' 60 8) 9 i",
          'zeroExtended': (x) => ': $x.zeroExtended'
              " = BitVec.setWidth 65 (a.extractLsb' 0 63) := by «bv»",
          'signExtended': (x) => ': $x.signExtended'
              " = BitVec.signExtend 65 (a.extractLsb' 0 63) := by «bv»",
          'concatenated': (x) => ': $x.concatenated.toNat'
              " = (a.extractLsb' 30 40).toNat * 2 ^ 30 + b.toNat :=\n"
              "  Spec.concat_toNat (a.extractLsb' 30 40) b",
        },
        samples: 96);
    await gate(
        'selection',
        'Concat_W2_W3_W1',
        {'a': 2, 'b': 3, 'c': 1},
        (i) => {
              'concatenated': [i.a, i.b, i.c].concat(),
              'reverseConcatenated': [i.a, i.b, i.c].rconcat(),
            },
        '(a : BitVec 2) (b : BitVec 3) (c : BitVec 1)',
        {
          'concatenated': (x) => ': $x.concatenated.toNat'
              ' = (a.toNat * 2 ^ 3 + b.toNat) * 2 ^ 1 + c.toNat := by\n'
              '  simp only [LeanGate_Concat_W2_W3_W1, Spec.concat_toNat]',
          'reverseConcatenated': (x) => ': $x.reverseConcatenated.toNat'
              ' = (c.toNat * 2 ^ 3 + b.toNat) * 2 ^ 2 + a.toNat := by\n'
              '  simp only [LeanGate_Concat_W2_W3_W1, Spec.concat_toNat]',
        });
    await gate(
        'selection',
        'WithSet_W6',
        {'a': 6, 'u': 2},
        (i) => {'y': i.a.withSet(3, i.u)},
        '(a : BitVec 6) (u : BitVec 2)',
        {
          'y': (x) => ': $x.y'
              ' = (a &&& 39#6) ||| (BitVec.setWidth 6 u <<< 3) := by «bv»'
        });
    await gate(
        'selection',
        'Derived_W4',
        {'a': 4},
        (i) => {
              'magnitude': i.a.abs(),
              'paddedHigh': i.a.pad(atLeast: 6, lsbs: false),
              'paddedLow': i.a.pad(atLeast: 6),
              'passed': Passthrough(i.a).out,
            },
        '(a : BitVec 4)',
        {
          // Two's complement absolute value.
          'magnitude': (x) =>
              ': $x.magnitude = if a.msb then -a else a := by «bv»',
          'paddedHigh': (x) =>
              ': $x.paddedHigh = BitVec.setWidth 6 a := by «bv»',
          'paddedLow': (x) => ': $x.paddedLow = a ++ 0#2 := by «bv»',
          'passed': (x) => ': $x.passed = a := by rfl',
        });
    // Selecting one of a list of signals by index.
    await gate(
        'selection',
        'Select_W2',
        {'s': 2, 'a': 2, 'b': 2, 'c': 2},
        (i) => {
              'indexed': [i.a, i.b, i.c].selectIndex(i.s),
              'defaulted': i.s.selectFrom([i.a, i.b, i.c], defaultValue: i.c),
              'member': i.s.isIn([i.a, i.b, 2]),
            },
        '(s a b c : BitVec 2)',
        {
          'indexed': (x) => ': $x.indexed = if s = 0#2 then a\n'
              '    else if s = 1#2 then b else if s = 2#2 then c else 0#2'
              ' := by «bv»',
          'defaulted': (x) => ': $x.defaulted = if s = 0#2 then a\n'
              '    else if s = 1#2 then b else c := by «bv»',
          'member': (x) =>
              ': $x.member = 1#1 ↔ s = a ∨ s = b ∨ s = 2#2 := by «bv»',
        });
    await gate('selection', 'Rewire_W6', {'a': 6, 'b': 2}, (i) {
      final chunks = i.a.split([1, 2, 3]);
      final rebuilt = Logic(name: 'rebuilt', width: 6)
        ..assignSubset([for (var bit = 0; bit < 4; bit++) i.a[bit]])
        ..assignSubset([i.b[1], i.b[0]], start: 4);
      return {
        'low': chunks[0],
        'middle': chunks[1],
        'high': chunks[2],
        'flat': i.a.packed,
        'rebuilt': rebuilt,
      };
    }, '(a : BitVec 6) (b : BitVec 2)', {
      'low': (x) => ": $x.low = a.extractLsb' 0 1 := by «bv»",
      'middle': (x) => ": $x.middle = a.extractLsb' 1 2 := by «bv»",
      'high': (x) => ": $x.high = a.extractLsb' 3 3 := by «bv»",
      'flat': (x) => ': $x.flat = a := by rfl',
      // Bits 0 to 3 from `a`, then the two bits of `b` exchanged.
      'rebuilt': (x) => ": $x.rebuilt = b.extractLsb' 0 1 ++\n"
          "    b.extractLsb' 1 1 ++ a.extractLsb' 0 4 := by «bv»",
    });

    await gate(
        'constant operands',
        'ConstantOperands_W4',
        {'a': 4},
        (i) => {
              'plus': i.a + 3,
              'minus': i.a - 5,
              'times': i.a * 3,
              'masked': i.a & Const(0xa, width: 4),
              'equals': i.a.eq(5),
              'below': i.a.lt(9),
              'member': i.a.isIn([1, 3, 12]),
              'over': i.a / 3,
              'modulo': i.a % 3,
              'squared': i.a.pow(2),
            },
        '(a : BitVec 4)',
        {
          'plus': (x) => ': $x.plus.toNat = (a.toNat + 3) % 2 ^ 4 :=\n'
              '  Spec.add_toNat a 3#4',
          'minus': (x) => ': $x.minus.toNat = (a.toNat + (2 ^ 4 - 5)) % 2 ^ 4'
              ' :=\n  Spec.sub_toNat a 5#4',
          'times': (x) => ': $x.times.toNat = a.toNat * 3 % 2 ^ 4 :=\n'
              '  Spec.mul_toNat a 3#4',
          // ROHD places a constant operand of `&` on the left.
          'masked': (x) => '(i : Nat) : $x.masked.getLsbD i'
              ' = ((10#4).getLsbD i && a.getLsbD i) :=\n'
              '  Spec.and_bit 10#4 a i',
          'equals': (x) => ': $x.equals = 1#1 ↔ a = 5#4 := Spec.eq_iff a 5#4',
          'below': (x) => ': $x.below = 1#1 ↔ a.toNat < 9 := Spec.lt_iff a 9#4',
          'member': (x) =>
              ': $x.member = 1#1 ↔ a = 1#4 ∨ a = 3#4 ∨ a = 12#4 := by «bv»',
          'over': (x) => ': $x.over.toNat = a.toNat / 3 :=\n'
              '  Spec.div_toNat a 3#4',
          'modulo': (x) => ': $x.modulo.toNat = a.toNat % 3 :=\n'
              '  Spec.mod_toNat a 3#4',
          'squared': (x) => ': $x.squared.toNat = a.toNat ^ 2 % 2 ^ 4 :=\n'
              '  Spec.pow_toNat a 2#4',
        });
  });

  tearDownAll(() async {
    await Simulator.reset();
  });

  group('Lean models of ROHD gates match ROHD and their specifications', () {
    for (final name in [
      'one-input',
      'two-input',
      'shift',
      'selection',
      'constant operands'
    ]) {
      test(name, () => runGroup(name), timeout: const Timeout.factor(4));
    }
  });

  test('width-uniform gates are one definition at every width built', () {
    expect(definitions.keys,
        ['Unary', 'Binary', 'Power', 'Shift', 'ShiftConstant', 'Mux']);
    definitions.forEach((name, hashes) {
      expect(hashes, hasLength(1), reason: '$name differs between widths.');
    });
  });

  test('ROHD leaves an output undefined exactly where expected', () {
    // Division and modulo by zero, and an index beyond the width, and
    // nothing else: every other output is compared with the model.
    expect(undefinedMismatches, isEmpty);
  });

  test('every ROHD gate class is co-simulated and proved', () {
    expect(cosimulated, unorderedEquals(leanGateClasses.keys));
    expect(proved, unorderedEquals(leanGateClasses.keys));
  });
}
