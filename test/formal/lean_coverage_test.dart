// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_coverage_test.dart
// Checks the inventories of ROHD constructs that the Lean tests cover
// against ROHD's own source, so that a construct added to ROHD cannot go
// unnoticed.
//
// 2026 November 25
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
library;

import 'dart:io';
import 'dart:isolate';

import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

/// ROHD's source files other than its examples, by path.
Future<Map<String, String>> _rohdSource() async {
  final library =
      await Isolate.resolvePackageUri(Uri.parse('package:rohd/rohd.dart'));
  final root = Directory.fromUri(library!.resolve('src/'));
  return {
    for (final file in root.listSync(recursive: true).whereType<File>())
      if (file.path.endsWith('.dart') && !file.path.contains('/examples/'))
        file.path.substring(root.path.length): file.readAsStringSync()
  };
}

/// The public classes that extend [root], directly or not.
Set<String> _publicDescendants(Map<String, String> source, String root) {
  final parent = <String, String>{};
  final declaration =
      RegExp(r'class\s+(\w+)\s*(<.*?>)?\s+extends\s+(\w+)', dotAll: true);
  for (final text in source.values) {
    for (final match in declaration.allMatches(text)) {
      parent[match[1]!] = match[3]!;
    }
  }
  bool descends(String name) {
    final seen = <String>{};
    for (var at = parent[name]; at != null && seen.add(at); at = parent[at]) {
      if (at == root) {
        return true;
      }
    }
    return false;
  }

  return {
    for (final name in parent.keys)
      if (!name.startsWith('_') && descends(name)) name
  };
}

/// Module classes that are modeled, with the construct inventory entry
/// that a structure test must exercise.
const _modeledModules = {
  'Combinational': 'Combinational',
  'Sequential': 'Sequential',
  'FlipFlop': 'FlipFlop',
};

/// Modeled primitives covered by dedicated parameterized-family tests rather
/// than the fixed gate/structure inventories.
const _familyModules = {
  // Symbolic dimensions, index capacity and raw four-state exceptional regions
  // are exercised in lean_layouts_test.dart.
  'ArrayIndex',
  // Uniform count-parametric kernels and raw field mappings are exercised in
  // lean_array_map_test.dart.
  'ArrayMap',
};

/// Module classes that the synthesizer rejects, each by a test in the
/// structure tests' "Unsupported constructs are rejected" group.
const _rejectedModules = {
  'ExternalSystemVerilogModule',
  'SimpleClockGenerator',
  'TriStateBuffer',
};

/// Module classes that need no model of their own.
const _otherModules = {
  // The abstract base of Combinational and Sequential.
  'Always',
  // A deprecated alias of Concat, which it extends.
  'Swizzle',
  // Created by ROHD's own backends; each extends BusSubset or Concat.
  'SynthArrayConcat',
  'SynthArraySlice',
  'SynthStructureConcat',
  'SynthStructureSlice',
};

/// Conditional classes, with their construct inventory entry.
const _conditionals = {
  'ConditionalAssign': 'ConditionalAssign',
  'ConditionalGroup': 'ConditionalGroup',
  'StructureConditionalGroup': 'structure assignment',
  'If': 'If',
  'Case': 'Case',
  'CaseZ': 'CaseZ',
};

/// The operators of `Logic`, with the gate class or construct that models
/// each.
const _operators = {
  '~': 'NotGate',
  '&': 'And2Gate',
  '|': 'Or2Gate',
  '^': 'Xor2Gate',
  '+': 'Add',
  '-': 'Subtract',
  '*': 'Multiply',
  '/': 'Divide',
  '%': 'Modulo',
  '>>': 'ARShift',
  '<<': 'LShift',
  '>>>': 'RShift',
  '>': 'GreaterThan',
  '>=': 'GreaterThanOrEqual',
  '[]': 'IndexGate',
  '<': 'ConditionalAssign',
};

/// The named members of `Logic` that build hardware. Each must be called
/// somewhere in the ROHD Lean tests.
const _members = {
  'pow', 'and', 'or', 'xor', 'eq', 'neq', 'lt', 'lte', 'gt', 'gte', //
  'incr', 'decr', 'mulAssign', 'divAssign', 'packed', 'slice', 'getRange',
  'split', 'zeroExtend', 'pad', 'abs', 'signExtend', 'withSet', 'replicate',
  'isIn', 'selectFrom',
};

/// Members of `Logic` returning a signal that build no hardware.
const _notHardware = {'srcConnection', 'clone', 'named'};

/// Functions and list extensions that build hardware. Each must be called
/// somewhere in the ROHD Lean tests.
const _functions = {'mux', 'flop', 'cases', 'concat', 'rconcat', 'selectIndex'};

/// Deprecated aliases of [_functions].
const _deprecatedFunctions = {'swizzle', 'rswizzle'};

void main() {
  late final Map<String, String> source;
  late final String tests;

  setUpAll(() async {
    source = await _rohdSource();
    tests = Directory('test/formal')
        .listSync()
        .whereType<File>()
        .where((file) => !file.path.endsWith('lean_coverage_test.dart'))
        .map((file) => file.readAsStringSync())
        .join('\n');
  });

  test('every ROHD module class is modeled, rejected, or accounted for', () {
    expect(
        _publicDescendants(source, 'Module'),
        unorderedEquals({
          ...leanGateClasses.keys,
          ..._modeledModules.keys,
          ..._familyModules,
          ..._rejectedModules,
          ..._otherModules,
        }),
        reason: "ROHD's module classes have changed: classify the new ones.");
    expect(leanRequiredConstructs, containsAll(_modeledModules.values));
  });

  test('every ROHD conditional class is modeled', () {
    expect(_publicDescendants(source, 'Conditional'),
        unorderedEquals(_conditionals.keys),
        reason: "ROHD's conditional classes have changed.");
    expect(leanRequiredConstructs, containsAll(_conditionals.values));
  });

  test('every hardware-building member of Logic is modeled', () {
    final member = RegExp(
        r'^  (?:Logic|Conditional|LogicType|List<Logic>)\??\s+(?:get\s+)?'
        r'(operator\s*\S+?|\w+)\s*(?:<[^>]*>)?\s*(?:\(|=>|\{)',
        multiLine: true);
    final found = {
      for (final match in member.allMatches(source['signals/logic.dart']!))
        if (!match[1]!.startsWith('_')) match[1]!
    };
    expect(
        found,
        unorderedEquals({
          for (final operator in _operators.keys) 'operator $operator',
          ..._members,
          ..._notHardware,
        }),
        reason: 'The members of Logic have changed: classify the new ones.');
    expect({...leanGateClasses.keys, ...leanRequiredConstructs},
        containsAll(_operators.values));
    for (final name in _members) {
      expect(tests, contains(RegExp('\\.$name\\b')),
          reason: 'No ROHD Lean test calls Logic.$name.');
    }
  });

  test('every hardware-building function is modeled', () {
    // Top-level functions, and the members of the extensions on lists of
    // signals.
    Iterable<String> declared(String path, {required bool members}) => RegExp(
            '^${members ? '  ' : ''}(?:Logic|LogicType)'
            r'\s+(\w+)\s*(?:<[^>]*>)?\s*\(',
            multiLine: true)
        .allMatches(source[path]!)
        .map((match) => match[1]!)
        .where((name) => !name.startsWith('_'));
    final found = {
      ...declared('concat.dart', members: true),
      ...declared('selection.dart', members: true),
      ...declared('modules/gates.dart', members: false),
      ...declared('modules/conditionals/flop.dart', members: false),
      ...declared('modules/conditionals/case.dart', members: false),
    };
    expect(found, unorderedEquals({..._functions, ..._deprecatedFunctions}),
        reason: "ROHD's functions have changed: classify the new ones.");
    for (final name in _functions) {
      expect(tests, contains(RegExp('\\b$name(<\\w+>)?\\(')),
          reason: 'No ROHD Lean test calls $name.');
    }
  });
}
