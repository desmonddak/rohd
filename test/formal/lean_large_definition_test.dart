// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_large_definition_test.dart
// Lean models of modules with more gates in one definition than Lean
// elaborates at the recursion depth of a generated file.
//
// 2026 November 30
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Lean checks take minutes when nothing has been checked before.
@TestOn('vm')
@Timeout(Duration(minutes: 20))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

/// A gate on a bit of [from] and [by] for each of [leaves], and the gates
/// that reduce those to one bit as a balanced tree: three `let` bindings
/// for each leaf, on paths of only a few gates.
Logic _fold(Logic from, Logic by, int leaves) {
  var level = [for (var i = 0; i < leaves; i++) from[i % from.width] ^ by];
  while (level.length > 1) {
    level = [
      for (var i = 0; i + 1 < level.length; i += 2) level[i] ^ level[i + 1],
      if (level.length.isOdd) level.last,
    ];
  }
  return level.single;
}

/// A tree of `leaves` leaves between its inputs and its output.
class _Tree extends Module {
  Logic get y => output('y');

  _Tree(Logic x, Logic k, int leaves)
      : super(definitionName: 'LeanLarge_Tree_$leaves', name: 'tree') {
    x = addInput('x', x, width: 4);
    k = addInput('k', k);
    addOutput('y') <= _fold(x, k, leaves);
  }
}

/// A [_Tree] and one gate more, so that the tree is a definition that
/// another uses.
class _AroundTree extends Module {
  _AroundTree(Logic x, Logic k, int leaves)
      : super(definitionName: 'LeanLarge_Around_$leaves', name: 'around') {
    x = addInput('x', x, width: 4);
    k = addInput('k', k);
    addOutput('y') <= ~_Tree(x, k, leaves).y;
  }
}

/// A register that gives a tree of `leaves` leaves over its value as an
/// output, and shifts that in: both the transition and the outputs that
/// depend on the state alone are large.
class _TreeRegister extends Module {
  _TreeRegister(Logic clk, Logic reset, Logic k, int leaves)
      : super(definitionName: 'LeanLarge_Register_$leaves', name: 'register') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    k = addInput('k', k);
    final q = Logic(name: 'q', width: 4);
    final folded = _fold(q, q[3], leaves);
    q <= flop(clk, [q.slice(2, 0), folded ^ k].concat(), reset: reset);
    addOutput('q', width: 4) <= q;
    addOutput('folded') <= folded;
  }
}

/// The commands in [source] that deepen Lean's recursion for one
/// definition, each with the line that follows it.
List<(int depth, String next)> _deepened(String source) {
  final lines = source.split('\n');
  final option = RegExp(r'^set_option maxRecDepth (\d+) in$');
  return [
    for (final (index, line) in lines.indexed)
      if (option.firstMatch(line) case final found?)
        (int.parse(found.group(1)!), lines[index + 1])
  ];
}

int _lets(String source) =>
    RegExp('^  let ', multiLine: true).allMatches(source).length;

void main() {
  tearDownAll(closeLeanSession);

  tearDown(() async {
    await Simulator.reset();
  });

  // With these leaves a definition has more bindings than Lean elaborates
  // under `maxRecDepth 4096`, of which 4,095 are too many.
  const large = 1400;

  Logic x() => Logic(name: 'x', width: 4);
  Logic k() => Logic(name: 'k');

  test('a definition within the depth of its file is written as before',
      () async {
    for (final leaves in [1, 100, 1300]) {
      final model = await leanModelOf(_Tree(x(), k(), leaves));
      expect(_deepened(model.topDefinition.source), isEmpty);
      await Simulator.reset();
    }
  });

  test('a larger definition is given the depth it needs', () async {
    final model = await leanModelOf(_Tree(x(), k(), large));
    final source = model.topDefinition.source;
    final bindings = _lets(source);
    expect(bindings, greaterThan(4095));
    final deepened = _deepened(source);
    expect(deepened, hasLength(1));
    expect(deepened.single.$1, greaterThan(bindings));
    expect(deepened.single.$2, startsWith('def LeanLarge_Tree_$large '));
    // The option is of that definition alone: the file keeps its own.
    expect(source, contains('\nset_option maxRecDepth 4096\n'));
  });

  test('the option precedes a definition and its comment', () async {
    final model =
        await leanModelOf(_TreeRegister(Logic(), Logic(), k(), large));
    final deepened = _deepened(model.topDefinition.source);
    expect(deepened.map((each) => each.$2), [
      startsWith('def LeanLarge_Register_$large.cycle '),
      startsWith('/-- Outputs that depend only on the state'),
    ]);
  });

  test('Lean elaborates a large definition and what uses it', () async {
    final around = await leanModelOf(_AroundTree(x(), k(), large));
    expect(_deepened(around.definitions.first.source), hasLength(1));
    expect(_deepened(around.topDefinition.source), isEmpty);
    final checks = LeanChecks()..add(around, around.exhaustiveGuards());
    await Simulator.reset();

    // As the top of a model, a definition is written into the check.
    final tree = await leanModelOf(_Tree(x(), k(), large));
    checks.add(tree, tree.exhaustiveGuards());
    await checks.run();
  });

  test('Lean elaborates a large transition and large state outputs', () async {
    final clk = SimpleClockGenerator(10).clk;
    final register =
        await leanModelOf(_TreeRegister(clk, Logic(name: 'reset'), k(), large));
    expect(_deepened(register.topDefinition.source), hasLength(2));
    final trace = await leanRandomCosim(register, clk, cycles: 12);
    await expectLeanProofs(register, trace);
  });
}
