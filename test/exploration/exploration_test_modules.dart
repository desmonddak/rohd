// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// exploration_test_modules.dart
// Modules for the tests of exploration, each written as an author would
// with no thought of being explored.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';

/// What these modules throw at arguments they do not support.
class UnsupportedException extends RohdException {
  /// Rejects with [message].
  UnsupportedException(super.message);
}

/// How a [Chain] combines its stages.
enum ChainOperation {
  /// Each stage is ANDed with the last.
  and,

  /// Each stage is XORed with the last.
  xor
}

/// A chain of `stages` gates on a bus, with an output that says how many
/// bits it takes to count the stages: a number that is no linear function
/// of them.
class Chain extends Module {
  /// The result of the chain.
  Logic get y => output('y');

  /// A chain on `a`, which must be at least three bits wide.
  Chain(Logic a,
      {required int stages,
      ChainOperation operation = ChainOperation.and,
      bool invert = false,
      Logic? enable,
      super.name = 'chain'})
      : super(definitionName: 'Chain_W${a.width}_S$stages') {
    if (a.width < 3) {
      throw UnsupportedException('A chain needs at least three bits.');
    }
    if (stages < 1) {
      throw RangeError.range(stages, 1, null, 'stages');
    }
    a = addInput('a', a, width: a.width);
    // Each stage takes the input turned by one bit, and not the stage
    // before twice: ROHD's simulator follows every path a change can take,
    // and those would double at every stage.
    final rotated = [a[0], a.getRange(1)].concat();
    var value = a;
    for (var stage = 0; stage < stages; stage++) {
      final next = Logic(name: 'stage$stage', width: a.width);
      next <=
          (operation == ChainOperation.and ? value & rotated : value ^ rotated);
      value = next;
    }
    if (enable != null) {
      enable = addInput('enable', enable);
      value = mux(enable, value, Const(0, width: a.width));
    }
    addOutput('y', width: a.width) <= (invert ? ~value : value);
    addOutput('count', width: stages.bitLength) <=
        Const(stages, width: stages.bitLength);
  }
}

/// A counter of `width` bits with a reset and an enable.
class Tally extends Module {
  /// The count.
  Logic get count => output('count');

  /// A counter clocked by `clk`.
  Tally(Logic clk, Logic reset, Logic enable, {int width = 4})
      : super(name: 'tally') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    enable = addInput('enable', enable);
    final count = addOutput('count', width: width);
    count <= flop(clk, count + 1, en: enable, reset: reset);
  }
}

/// A module built around an operation that its user supplies, which
/// cannot be made up.
class Applied extends Module {
  /// Applies [operation] to [a] and [b].
  Applied(Logic a, Logic b, Logic Function(Logic a, Logic b) operation)
      : super(name: 'applied') {
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    addOutput('y', width: a.width) <= operation(a, b);
  }
}

/// The ports that a [Selector] chooses between.
class Choices {
  /// The alternatives.
  final List<Logic> alternatives;

  /// Which to take.
  final Logic select;

  /// Alternatives chosen between by [select].
  Choices(this.alternatives, this.select);
}

/// Chooses one of several buses, which are given to it in a class of
/// their own.
class Selector extends Module {
  /// Chooses among [choices].
  Selector(Choices choices) : super(name: 'selector') {
    final select =
        addInput('select', choices.select, width: choices.select.width);
    final alternatives = [
      for (final (index, alternative) in choices.alternatives.indexed)
        addInput('alternative$index', alternative, width: alternative.width)
    ];
    if (1 << select.width < alternatives.length) {
      throw UnsupportedException('The select is too narrow.');
    }
    var chosen = alternatives.first;
    for (final (index, alternative) in alternatives.indexed.skip(1)) {
      chosen = mux(select.eq(index), alternative, chosen);
    }
    addOutput('y', width: chosen.width) <= chosen;
  }
}
