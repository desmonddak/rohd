// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_parameterization.dart
// Explicit natural-number parameters for dependent-width Lean models.
//
// 2026 December 1
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';

/// A natural-number expression shared by a generator and its Lean model.
sealed class LeanWidthExpr {
  /// Creates an expression.
  const LeanWidthExpr();

  /// A named generator parameter.
  const factory LeanWidthExpr.parameter(String name) = _Parameter;

  /// A nonnegative constant.
  const factory LeanWidthExpr.constant(int value) = _Constant;

  /// This expression plus [other].
  LeanWidthExpr operator +(LeanWidthExpr other) => _Binary(this, '+', other);

  /// This expression multiplied by [other].
  LeanWidthExpr operator *(LeanWidthExpr other) => _Binary(this, '*', other);

  /// Natural-number subtraction, truncated at zero.
  LeanWidthExpr operator -(LeanWidthExpr other) => _Binary(this, '-', other);

  /// Floor division; the viable region requires a positive divisor.
  LeanWidthExpr operator ~/(LeanWidthExpr other) => _Binary(this, '/', other);

  /// Remainder; the viable region requires a positive divisor.
  LeanWidthExpr operator %(LeanWidthExpr other) => _Binary(this, '%', other);

  /// Natural-number exponentiation, including `0 ^ 0 = 1`.
  LeanWidthExpr pow(LeanWidthExpr exponent) => _Binary(this, '^', exponent);

  /// Ceiling division; the viable region requires a positive divisor.
  LeanWidthExpr ceilDiv(LeanWidthExpr divisor) =>
      (this + divisor - const LeanWidthExpr.constant(1)) ~/ divisor;

  /// The least multiple of [alignment] no smaller than this expression.
  LeanWidthExpr roundUpTo(LeanWidthExpr alignment) =>
      ceilDiv(alignment) * alignment;

  /// The greatest multiple of [alignment] no larger than this expression.
  LeanWidthExpr roundDownTo(LeanWidthExpr alignment) =>
      (this ~/ alignment) * alignment;

  /// Floor base-two logarithm, with zero mapped to zero.
  LeanWidthExpr get log2Floor => _Unary(this, 'floor');

  /// Ceiling base-two logarithm, with zero and one mapped to zero.
  LeanWidthExpr get log2Ceil => _Unary(this, 'ceil');

  /// Bits needed to represent this value, with zero mapped to zero.
  ///
  /// Unlike [log2Ceil], this represents a full capacity at powers of two.
  LeanWidthExpr get bitLength => _Unary(this, 'bits');

  /// The larger of this expression and [other].
  LeanWidthExpr max(LeanWidthExpr other) => _Binary(this, 'max', other);

  /// The smaller of this expression and [other].
  LeanWidthExpr min(LeanWidthExpr other) => _Binary(this, 'min', other);

  /// Requires this expression to be less than [other].
  LeanWidthConstraint lt(LeanWidthExpr other) =>
      LeanWidthConstraint.less(this, other);

  /// Requires this expression to be no larger than [other].
  LeanWidthConstraint le(LeanWidthExpr other) =>
      LeanWidthConstraint.atMost(this, other);

  /// Requires equality with [other].
  LeanWidthConstraint eq(LeanWidthExpr other) =>
      LeanWidthConstraint.equal(this, other);

  /// Requires inequality with [other].
  LeanWidthConstraint ne(LeanWidthExpr other) =>
      LeanWidthConstraint.notEqual(this, other);

  /// Requires this positive divisor to divide [other].
  LeanWidthConstraint divides(LeanWidthExpr other) =>
      LeanWidthConstraint.divides(this, other);

  /// Requires equal residues modulo positive [modulus].
  LeanWidthConstraint congruentTo(LeanWidthExpr other, LeanWidthExpr modulus) =>
      (this % modulus).eq(other % modulus);

  /// The parenthesized Lean natural-number term.
  String get lean;

  /// Evaluates without machine-integer overflow, rejecting unknown names.
  BigInt evaluate(Map<String, int> values);

  /// Replaces parameter names with expressions in a parent's parameter space.
  LeanWidthExpr substitute(Map<String, LeanWidthExpr> arguments);

  /// Side conditions needed to interpret partial generator operations.
  List<LeanWidthConstraint> get requirements => const [];

  /// A conservative algebraic identity key, not evidence of equality.
  ///
  /// Synthesis still asks Lean to check the corresponding transports.
  String get equalityKey => _polynomialKey(_polynomial(this));
}

typedef _Polynomial = Map<String, BigInt>;

_Polynomial _polynomial(LeanWidthExpr expression) {
  if (expression is _Constant) {
    return expression.value == 0 ? {} : {'': BigInt.from(expression.value)};
  }
  if (expression is _Binary &&
      (expression.operatorName == '+' || expression.operatorName == '*')) {
    final a = _polynomial(expression.left);
    final b = _polynomial(expression.right);
    final result = <String, BigInt>{};
    void add(String monomial, BigInt coefficient) {
      result[monomial] = (result[monomial] ?? BigInt.zero) + coefficient;
    }

    if (expression.operatorName == '+') {
      for (final term in [...a.entries, ...b.entries]) {
        add(term.key, term.value);
      }
    } else {
      for (final left in a.entries) {
        for (final right in b.entries) {
          final factors = [
            if (left.key.isNotEmpty) ...left.key.split('|'),
            if (right.key.isNotEmpty) ...right.key.split('|')
          ]..sort();
          add(factors.join('|'), left.value * right.value);
        }
      }
    }
    return result;
  }
  final String atom;
  if (expression is _Parameter) {
    atom = 'parameter:${expression.name}';
  } else if (expression is _Binary) {
    atom = '${expression.operatorName}'
        '(${expression.left.equalityKey},${expression.right.equalityKey})';
  } else if (expression is _Unary) {
    atom = '${expression.operation}(${expression.operand.equalityKey})';
  } else if (expression is _Selected) {
    atom = 'if(${expression.condition.lean},'
        '${expression.whenTrue.equalityKey},'
        '${expression.whenFalse.equalityKey})';
  } else {
    throw StateError('Unsupported width expression.');
  }
  // Encode opaque atoms so polynomial separators cannot occur inside them.
  return {
    atom.codeUnits.map((unit) => unit.toRadixString(16)).join('_'): BigInt.one
  };
}

String _polynomialKey(_Polynomial terms) =>
    (terms.keys.toList()..sort()).map((key) => '${terms[key]}:$key').join(';');

class _Parameter extends LeanWidthExpr {
  final String name;
  const _Parameter(this.name);

  @override
  String get lean => name;

  @override
  BigInt evaluate(Map<String, int> values) {
    final value = values[name];
    if (value == null || value < 0) {
      throw ArgumentError.value(name, 'parameter', 'Unknown or negative.');
    }
    return BigInt.from(value);
  }

  @override
  LeanWidthExpr substitute(Map<String, LeanWidthExpr> arguments) =>
      arguments[name] ??
      (throw ArgumentError.value(name, 'parameter', 'Missing child argument.'));
}

class _Constant extends LeanWidthExpr {
  final int value;
  const _Constant(this.value);

  @override
  String get lean => '$value';

  @override
  BigInt evaluate(Map<String, int> values) {
    if (value < 0) {
      throw ArgumentError.value(value, 'constant', 'Must be nonnegative.');
    }
    return BigInt.from(value);
  }

  @override
  LeanWidthExpr substitute(Map<String, LeanWidthExpr> arguments) => this;
}

class _Binary extends LeanWidthExpr {
  final LeanWidthExpr left;
  final String operatorName;
  final LeanWidthExpr right;
  const _Binary(this.left, this.operatorName, this.right);

  @override
  String get lean => operatorName == 'max' || operatorName == 'min'
      ? '($operatorName ${left.lean} ${right.lean})'
      : '(${left.lean} $operatorName ${right.lean})';

  @override
  BigInt evaluate(Map<String, int> values) {
    final a = left.evaluate(values);
    final b = right.evaluate(values);
    return switch (operatorName) {
      '+' => a + b,
      '*' => a * b,
      '-' => a >= b ? a - b : BigInt.zero,
      '/' => b == BigInt.zero
          ? throw ArgumentError('Width divisor must be positive.')
          : a ~/ b,
      '%' => b == BigInt.zero
          ? throw ArgumentError('Width modulus must be positive.')
          : a % b,
      '^' => _pow(a, b),
      'max' => a >= b ? a : b,
      'min' => a <= b ? a : b,
      _ => throw StateError('Unknown parameter operator $operatorName.'),
    };
  }

  @override
  LeanWidthExpr substitute(Map<String, LeanWidthExpr> arguments) => _Binary(
      left.substitute(arguments), operatorName, right.substitute(arguments));

  @override
  List<LeanWidthConstraint> get requirements => [
        ...left.requirements,
        ...right.requirements,
        if (operatorName == '/' || operatorName == '%')
          LeanWidthConstraint.less(const LeanWidthExpr.constant(0), right),
      ];
}

BigInt _pow(BigInt base, BigInt exponent) {
  var result = BigInt.one;
  var factor = base;
  var remaining = exponent;
  while (remaining > BigInt.zero) {
    if (remaining.isOdd) {
      result *= factor;
    }
    remaining >>= 1;
    if (remaining > BigInt.zero) {
      factor *= factor;
    }
  }
  return result;
}

class _Unary extends LeanWidthExpr {
  final LeanWidthExpr operand;
  final String operation;
  const _Unary(this.operand, this.operation);

  @override
  String get lean {
    final value = operand.lean;
    return switch (operation) {
      'floor' => '(Nat.log2 $value)',
      'ceil' => '(if $value <= 1 then 0 else Nat.log2 ($value - 1) + 1)',
      _ => '(if $value = 0 then 0 else Nat.log2 $value + 1)',
    };
  }

  @override
  BigInt evaluate(Map<String, int> values) {
    final value = operand.evaluate(values);
    final result = switch (operation) {
      'floor' => value == BigInt.zero ? 0 : value.bitLength - 1,
      'ceil' => value <= BigInt.one ? 0 : (value - BigInt.one).bitLength,
      _ => value.bitLength,
    };
    return BigInt.from(result);
  }

  @override
  LeanWidthExpr substitute(Map<String, LeanWidthExpr> arguments) =>
      _Unary(operand.substitute(arguments), operation);

  @override
  List<LeanWidthConstraint> get requirements => operand.requirements;
}

/// A symbolic predicate defining a region of natural-number parameters.
///
/// Composition preserves the expression tree in Lean. Partial arithmetic
/// must be defined in every branch, including branches not selected by the
/// built configuration; its [requirements] are included in `Valid`.
sealed class LeanParameterPredicate {
  /// Creates a predicate.
  const LeanParameterPredicate();

  /// Conjunction of this predicate and [other].
  LeanParameterPredicate operator &(LeanParameterPredicate other) =>
      _CompoundPredicate(this, 'and', other);

  /// Disjunction of this predicate and [other].
  LeanParameterPredicate operator |(LeanParameterPredicate other) =>
      _CompoundPredicate(this, 'or', other);

  /// Negation of this predicate.
  // ignore: use_to_and_as_if_applicable
  LeanParameterPredicate operator ~() => _NegatedPredicate(this);

  /// Requires [other] whenever this predicate holds.
  LeanParameterPredicate implies(LeanParameterPredicate other) =>
      _CompoundPredicate(this, 'implies', other);

  /// Equivalence of this predicate and [other].
  LeanParameterPredicate iff(LeanParameterPredicate other) =>
      _CompoundPredicate(this, 'iff', other);

  /// Chooses a parameter expression using this predicate.
  LeanWidthExpr choose(LeanWidthExpr whenTrue, LeanWidthExpr whenFalse) =>
      _Selected(this, whenTrue, whenFalse);

  /// The Lean proposition.
  String get lean;

  /// Whether the built configuration satisfies this predicate.
  bool holds(Map<String, int> values);

  /// Arithmetic definedness conditions from every branch.
  List<LeanWidthConstraint> get requirements;

  /// Instantiates this predicate in a parent's parameter space.
  LeanParameterPredicate substitute(Map<String, LeanWidthExpr> arguments);
}

class _CompoundPredicate extends LeanParameterPredicate {
  final LeanParameterPredicate left;
  final String operation;
  final LeanParameterPredicate right;
  const _CompoundPredicate(this.left, this.operation, this.right);

  @override
  String get lean => switch (operation) {
        'and' => '(And (${left.lean}) (${right.lean}))',
        'or' => '(Or (${left.lean}) (${right.lean}))',
        'implies' => '((${left.lean}) -> (${right.lean}))',
        'iff' => '(Iff (${left.lean}) (${right.lean}))',
        _ => throw StateError('Unknown predicate operator $operation.'),
      };

  @override
  bool holds(Map<String, int> values) {
    final a = left.holds(values);
    final b = right.holds(values);
    return switch (operation) {
      'and' => a && b,
      'or' => a || b,
      'implies' => !a || b,
      'iff' => a == b,
      _ => throw StateError('Unknown predicate operator $operation.'),
    };
  }

  @override
  List<LeanWidthConstraint> get requirements =>
      [...left.requirements, ...right.requirements];

  @override
  LeanParameterPredicate substitute(Map<String, LeanWidthExpr> arguments) =>
      _CompoundPredicate(
          left.substitute(arguments), operation, right.substitute(arguments));
}

class _NegatedPredicate extends LeanParameterPredicate {
  final LeanParameterPredicate operand;
  const _NegatedPredicate(this.operand);

  @override
  String get lean => '(Not (${operand.lean}))';

  @override
  bool holds(Map<String, int> values) => !operand.holds(values);

  @override
  List<LeanWidthConstraint> get requirements => operand.requirements;

  @override
  LeanParameterPredicate substitute(Map<String, LeanWidthExpr> arguments) =>
      _NegatedPredicate(operand.substitute(arguments));
}

class _Selected extends LeanWidthExpr {
  final LeanParameterPredicate condition;
  final LeanWidthExpr whenTrue;
  final LeanWidthExpr whenFalse;
  const _Selected(this.condition, this.whenTrue, this.whenFalse);

  @override
  String get lean =>
      '(if ${condition.lean} then ${whenTrue.lean} else ${whenFalse.lean})';

  @override
  BigInt evaluate(Map<String, int> values) {
    final selected = condition.holds(values);
    final a = whenTrue.evaluate(values);
    final b = whenFalse.evaluate(values);
    return selected ? a : b;
  }

  @override
  List<LeanWidthConstraint> get requirements => [
        ...condition.requirements,
        ...whenTrue.requirements,
        ...whenFalse.requirements
      ];

  @override
  LeanWidthExpr substitute(Map<String, LeanWidthExpr> arguments) => _Selected(
      condition.substitute(arguments),
      whenTrue.substitute(arguments),
      whenFalse.substitute(arguments));
}

/// An arithmetic constraint defining a viable generator region.
class LeanWidthConstraint extends LeanParameterPredicate {
  /// The left expression.
  final LeanWidthExpr left;

  /// The right expression.
  final LeanWidthExpr right;

  final String _relation;

  /// Requires [left] to be strictly smaller than [right].
  const LeanWidthConstraint.less(this.left, this.right) : _relation = '<';

  /// Requires [left] to be no larger than [right].
  const LeanWidthConstraint.atMost(this.left, this.right) : _relation = '<=';

  /// Requires both expressions to be equal.
  const LeanWidthConstraint.equal(this.left, this.right) : _relation = '=';

  /// Requires the expressions to differ.
  const LeanWidthConstraint.notEqual(this.left, this.right) : _relation = '!=';

  /// Requires positive [left] to divide [right].
  const LeanWidthConstraint.divides(this.left, this.right) : _relation = 'dvd';

  /// The Lean proposition, over the generator's natural-number parameters.
  @override
  String get lean => switch (_relation) {
        'dvd' => '(Dvd.dvd ${left.lean} ${right.lean})',
        '!=' => '(Ne ${left.lean} ${right.lean})',
        _ => '${left.lean} $_relation ${right.lean}',
      };

  /// Whether this configuration satisfies the constraint.
  @override
  bool holds(Map<String, int> values) {
    final a = left.evaluate(values);
    final b = right.evaluate(values);
    return switch (_relation) {
      '<' => a < b,
      '<=' => a <= b,
      '=' => a == b,
      '!=' => a != b,
      'dvd' => a == BigInt.zero
          ? throw ArgumentError('Parameter divisor must be positive.')
          : b % a == BigInt.zero,
      _ => throw StateError('Unknown constraint relation $_relation.'),
    };
  }

  /// Instantiates a child's constraint in its parent's parameter space.
  @override
  LeanWidthConstraint substitute(Map<String, LeanWidthExpr> arguments) {
    final a = left.substitute(arguments);
    final b = right.substitute(arguments);
    return switch (_relation) {
      '<' => LeanWidthConstraint.less(a, b),
      '<=' => LeanWidthConstraint.atMost(a, b),
      '=' => LeanWidthConstraint.equal(a, b),
      '!=' => LeanWidthConstraint.notEqual(a, b),
      'dvd' => LeanWidthConstraint.divides(a, b),
      _ => throw StateError('Unknown constraint relation $_relation.'),
    };
  }

  @override
  List<LeanWidthConstraint> get requirements => [
        ...left.requirements,
        ...right.requirements,
        if (_relation == 'dvd')
          LeanWidthConstraint.less(const LeanWidthExpr.constant(0), left)
      ];
}

/// Symbolic bounds and direction of a [BusSubset].
class LeanSlice {
  /// Lowest selected source index, independent of [reversed].
  final LeanWidthExpr start;

  /// Number of selected bits.
  final LeanWidthExpr length;

  /// Whether output bit zero is the highest selected source index.
  final bool reversed;

  /// Declares bounds; synthesis checks them against the built primitive.
  const LeanSlice(
      {required this.start, required this.length, this.reversed = false});
}

/// A checked constant CaseZ pattern with parameter-dependent bit runs.
///
/// Each segment is a symbolic width and a single 0/1/X/Z bit, ordered from
/// most-significant to least-significant. Segment widths may be zero. The
/// complete pattern must match its actual [Const] at the built configuration;
/// it is not inferred from that constant's sampled numeric value.
class LeanCaseZPattern {
  /// Symbolic bit runs, in most-significant-first order.
  final List<(LeanWidthExpr, LogicValue)> segments;

  /// Declares a nonempty sequence of single-bit runs.
  LeanCaseZPattern(List<(LeanWidthExpr, LogicValue)> segments)
      : segments = List.unmodifiable(segments) {
    if (segments.isEmpty || segments.any((segment) => segment.$2.width != 1)) {
      throw ArgumentError.value(
          segments, 'segments', 'Use nonempty runs of single logic bits.');
    }
  }

  /// The total symbolic width.
  LeanWidthExpr get width =>
      segments.map((segment) => segment.$1).reduce((a, b) => a + b);

  /// Whether this schema reproduces every rail of the configured constant.
  bool matches(LogicValue constant, Map<String, int> values) =>
      width.evaluate(values) == BigInt.from(constant.width) &&
      segments
              .map((segment) => LogicValue.filled(
                  segment.$1.evaluate(values).toInt(), segment.$2))
              .toList()
              .concat() ==
          constant;

  /// The dual-rail Lean term for the entire symbolic family.
  String get lean => segments.map((segment) {
        final (size, bit) = segment;
        if (bit == LogicValue.zero) {
          return 'Rohd.LV.ofBV 0#${size.lean}';
        }
        if (bit == LogicValue.one) {
          return 'Rohd.LV.ofBV (BitVec.allOnes ${size.lean})';
        }
        if (bit == LogicValue.x) {
          return 'Rohd.LV.allX ${size.lean}';
        }
        return 'Rohd.LV.mk (BitVec.allOnes ${size.lean})'
            ' (BitVec.allOnes ${size.lean})';
      }).reduce((high, low) => 'Rohd.LV.append ($high) ($low)');
}

/// A checked destination-to-source element permutation.
///
/// [forward] and [backward] use the reserved natural variable `index`, in
/// addition to the module parameters. [proof] must prove boundedness and both
/// inverse laws for every index at every legal parameter tuple. Synthesis also
/// checks every configured leaf connection; seed equality alone is
/// insufficient.
class LeanArrayPermutation {
  /// The array whose elements supply the destination.
  final LogicStructure source;

  /// Destination-to-source index expression.
  final LeanWidthExpr forward;

  /// Source-to-destination index expression.
  final LeanWidthExpr backward;

  /// Lean tactics proving `Spec.ArrayPermutation.Laws count forward backward`.
  ///
  /// The enclosing `hvalid` is available only in validity-dependent models.
  /// Expressions requiring partial-operation side conditions are rejected.
  final String proof;

  /// Declares a permutation whose element order is checked, not inferred.
  LeanArrayPermutation(
      {required this.source,
      required this.forward,
      required this.backward,
      required this.proof}) {
    if (proof.trim().isEmpty ||
        forward.requirements.isNotEmpty ||
        backward.requirements.isNotEmpty) {
      throw ArgumentError(
          'Provide inverse-law tactics and total index expressions.');
    }
  }
}

/// A checked bank with one independent clock/reset/enable per array element.
///
/// Every destination element must be driven by its own direct child
/// [FlipFlop]. Controls are annotated arrays of one-bit elements with the
/// same symbolic cardinality as [data] and [resetValues]. Only four-state
/// settled-event modeling is supported; this is not physical CDC analysis.
class LeanArrayRegisterBank {
  /// Input payload array.
  final LogicStructure data;

  /// Input array with one direct positive-edge clock per payload element.
  final LogicStructure clocks;

  /// One enable per payload element.
  final LogicStructure enables;

  /// Input array with one reset per payload element.
  final LogicStructure resets;

  /// Dynamic reset payloads, with the same typed layout as [data].
  final LogicStructure resetValues;

  /// Whether reset assertion triggers capture without a clock edge.
  final bool asyncReset;

  /// Whether each reset is inverted immediately before its register input.
  final bool activeLow;

  /// Declares the exact bank topology checked against all configured flops.
  const LeanArrayRegisterBank(
      {required this.data,
      required this.clocks,
      required this.enables,
      required this.resets,
      required this.resetValues,
      this.asyncReset = false,
      this.activeLow = false});
}

/// Explicit parameter provenance for one elaborated module.
///
/// [values] describe the built configuration, not constants to substitute
/// into the generated Lean definition. [widths] seed symbolic signal widths;
/// connections, ordinary gates, concatenations, registers, slices, and
/// replications propagate them. Other unannotated widths remain concrete.
///
/// Synthesis validates the configuration against every declared expression.
/// Lean must still prove properties under the emitted `Valid` predicate and
/// any claim that several regions cover the generator's entire legal domain.
class LeanParameterization {
  /// Natural-number parameter values, in declaration order.
  final Map<String, int> values;

  /// Declared signal widths, normally on the module's input ports.
  ///
  /// For fixed structured layouts, declare scalar field widths. Their packed
  /// totals and offsets are derived from the actual nested element order.
  final Map<Logic, LeanWidthExpr> widths;

  /// Symbolic dimensions of whole-array ports and signals.
  ///
  /// Keys must be [TypedLogicArray]s (including [LogicArray]s). Each expression
  /// must match the corresponding elaborated dimension. Declare scalar field
  /// widths in [widths]; every array element must have the same symbolic field
  /// layout. Whole-array wiring, muxes and [FlipFlop]s retain symbolic counts.
  /// Element reads require [arrayIndices]; seed-sized rewiring is rejected.
  final Map<LogicStructure, List<LeanWidthExpr>> arrayDimensions;

  /// Generator-time coordinates of selected symbolic-array elements.
  ///
  /// Keys are the actual configured elements in a [TypedLogicArray]'s
  /// `arrayElements`, not arbitrary scalar fields within an element. Each
  /// coordinate must match the elaborated selection. Synthesis derives the
  /// packed offset using [arrayDimensions] and adds strict per-axis bounds
  /// to `Valid`. This does not describe runtime index signals or array maps.
  final Map<Logic, List<LeanWidthExpr>> arrayIndices;

  /// Checked rank-two structural transposes, from target array to source.
  ///
  /// Both arrays must have [arrayDimensions] annotations, with dimensions
  /// swapped symbolically. Synthesis verifies every element's ordered scalar
  /// connections against the transpose before emitting a symbolic permutation.
  /// This can bind existing [TypedLogicArray.transpose] hardware without
  /// treating arbitrary seed-sized rewiring as a uniform family.
  final Map<LogicStructure, LogicStructure> arrayTransposes;

  /// Checked flattened element permutations with symbolic inverse laws.
  ///
  /// Source and destination need compatible annotated dimensions and element
  /// layouts. The module parameter name `index` is reserved for these schemas.
  final Map<LogicStructure, LeanArrayPermutation> arrayPermutations;

  /// Checked independently clocked per-element array-register banks.
  final Map<LogicStructure, LeanArrayRegisterBank> arrayRegisterBanks;

  /// Checked symbolic constant-pattern schemas for four-state [CaseZ] items.
  ///
  /// Every declared constant must be used by a modeled CaseZ condition. To
  /// keep the selector symbolic, give every pattern a compatible schema.
  final Map<Const, LeanCaseZPattern> caseZPatterns;

  /// Parameter-dependent slice bounds and directions.
  final Map<BusSubset, LeanSlice> slices;

  /// Parameter-dependent replication counts.
  final Map<ReplicationOp, LeanWidthExpr> replications;

  /// Expressions instantiating each parameterized child's parameters.
  final Map<Module, Map<String, LeanWidthExpr>> children;

  /// Additional assumptions defining this region.
  final List<LeanParameterPredicate> constraints;

  /// Lean tactics proving width equalities under this module's `Valid`.
  ///
  /// Supplying this opts into models whose functions require a `Valid` proof.
  /// The generator unfolds that proof into the local context before running
  /// these tactics. For bounded natural subtraction, `omega` is sufficient.
  /// Every transport is checked by Lean; seed equality is never evidence.
  /// Parents automatically carry validity evidence for children that need it.
  final String? widthEqualityProof;

  /// Declares a region and how its parameters occur in the built hardware.
  LeanParameterization({
    required Map<String, int> values,
    required Map<Logic, LeanWidthExpr> widths,
    Map<LogicStructure, List<LeanWidthExpr>> arrayDimensions = const {},
    Map<Logic, List<LeanWidthExpr>> arrayIndices = const {},
    Map<LogicStructure, LogicStructure> arrayTransposes = const {},
    Map<LogicStructure, LeanArrayPermutation> arrayPermutations = const {},
    Map<LogicStructure, LeanArrayRegisterBank> arrayRegisterBanks = const {},
    Map<Const, LeanCaseZPattern> caseZPatterns = const {},
    Map<BusSubset, LeanSlice> slices = const {},
    Map<ReplicationOp, LeanWidthExpr> replications = const {},
    Map<Module, Map<String, LeanWidthExpr>> children = const {},
    List<LeanParameterPredicate> constraints = const [],
    this.widthEqualityProof,
  })  : values = Map.unmodifiable(values),
        widths = Map.unmodifiable(widths),
        arrayDimensions = Map.unmodifiable({
          for (final entry in arrayDimensions.entries)
            entry.key: List<LeanWidthExpr>.unmodifiable(entry.value)
        }),
        arrayIndices = Map.unmodifiable({
          for (final entry in arrayIndices.entries)
            entry.key: List<LeanWidthExpr>.unmodifiable(entry.value)
        }),
        arrayTransposes = Map.unmodifiable(arrayTransposes),
        arrayPermutations = Map.unmodifiable(arrayPermutations),
        arrayRegisterBanks = Map.unmodifiable(arrayRegisterBanks),
        caseZPatterns = Map.unmodifiable(caseZPatterns),
        slices = Map.unmodifiable(slices),
        replications = Map.unmodifiable(replications),
        children = Map.unmodifiable({
          for (final child in children.entries)
            child.key: Map<String, LeanWidthExpr>.unmodifiable(child.value)
        }),
        constraints = List.unmodifiable(constraints);
}
