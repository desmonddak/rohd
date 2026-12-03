// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_rohd_test_helpers.dart
// Shared helpers for ROHD-level Lean model tests.
//
// 2026 November 24
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:math';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';

export 'package:rohd/lean.dart' show rohdEventTrace;

/// The kinds of ROHD construct found in every module modeled through
/// [leanDutModel] or [leanModelOf], for checking that tests cover them all.
final Set<String> leanConstructsSeen = {};

void _noteConditionals(List<Conditional> conditionals) {
  for (final conditional in conditionals) {
    if (conditional is ConditionalAssign) {
      leanConstructsSeen.add('ConditionalAssign');
    } else if (conditional is If) {
      leanConstructsSeen.add('If');
      final branches = conditional.iffs;
      if (branches.any((b) => b is Else)) {
        leanConstructsSeen.add('Else');
      }
      if (branches.where((b) => b is! Else).length > 1) {
        leanConstructsSeen.add('ElseIf');
      }
      for (final branch in branches) {
        _noteConditionals(branch.then);
      }
    } else if (conditional is Case) {
      leanConstructsSeen.add(conditional is CaseZ ? 'CaseZ' : 'Case');
      if (conditional.conditionalType != ConditionalType.none) {
        leanConstructsSeen.add('Case (${conditional.conditionalType.name})');
      }
      for (final item in conditional.items) {
        _noteConditionals(item.then);
      }
      _noteConditionals(conditional.defaultItem ?? const []);
    } else if (conditional is ConditionalGroup) {
      // Assigning a whole structure produces a specialized group.
      leanConstructsSeen.add(conditional.runtimeType == ConditionalGroup
          ? 'ConditionalGroup'
          : 'structure assignment');
      _noteConditionals(conditional.conditionals);
    }
  }
}

void _noteConstructs(Module module, {bool isTop = true}) {
  for (final port in [...module.inputs.values, ...module.outputs.values]) {
    if (port is LogicArray) {
      leanConstructsSeen.add('LogicArray port');
    } else if (port is TypedLogicArray) {
      leanConstructsSeen.add('TypedLogicArray port');
    } else if (port is LogicStructure) {
      leanConstructsSeen.add('LogicStructure port');
    }
  }
  if (module.internalSignals.any((signal) => signal is LogicEnum)) {
    leanConstructsSeen.add('LogicEnum');
  }
  String typed(String kind, Logic output) =>
      output is LogicStructure ? '$kind (structured)' : kind;
  if (module is Combinational) {
    leanConstructsSeen.add('Combinational');
    _noteConditionals(module.conditionals);
  } else if (module is Sequential) {
    leanConstructsSeen.add('Sequential');
    _noteConditionals(module.conditionals);
  } else if (module is FlipFlop) {
    leanConstructsSeen.add(typed('FlipFlop', module.q));
  } else if (module is Mux) {
    leanConstructsSeen.add(typed('Mux', module.out));
  } else if (module is Passthrough) {
    leanConstructsSeen.add(typed('Passthrough', module.out));
  } else if (!isTop && LeanSynthesizer().generatesDefinition(module)) {
    leanConstructsSeen.add('child module');
  }
  for (final sub in module.subModules) {
    _noteConstructs(sub, isTop: false);
  }
}

/// Builds the outputs of a test module from its registered inputs.
typedef LeanDutBuilder = Map<String, Logic> Function(Map<String, Logic> inputs);

/// A module wrapping a function of free inputs, so that individual ROHD
/// operations can be modeled and co-simulated in isolation.
class LeanTestDut extends Module {
  /// Registers [inputs] as ports and exposes each signal returned by [build]
  /// (called with the registered inputs) as an output of the same name.
  LeanTestDut(
      String definitionName, Map<String, Logic> inputs, LeanDutBuilder build)
      : super(definitionName: definitionName, name: 'dut') {
    final registered = {
      for (final e in inputs.entries)
        e.key: addInput(e.key, e.value, width: e.value.width)
    };
    build(registered).forEach((name, signal) {
      addOutput(name, width: signal.width) <= signal;
    });
  }
}

/// Builds a [LeanTestDut] named [definitionName] with fresh input signals of
/// the given [widths] (or the provided [signals], by name) and returns its
/// Lean model.
Future<LeanModel> leanDutModel(
    String definitionName, Map<String, int> widths, LeanDutBuilder build,
    {LeanSynthesizer? synthesizer,
    Map<String, Logic> signals = const {}}) async {
  final dut = LeanTestDut(
      definitionName,
      {
        for (final e in widths.entries)
          e.key: signals[e.key] ?? Logic(name: e.key, width: e.value)
      },
      build);
  await dut.build();
  _noteConstructs(dut);
  return LeanModel(dut, synthesizer: synthesizer);
}

/// Builds [module] and returns its Lean model.
Future<LeanModel> leanModelOf(Module module,
    {LeanSynthesizer? synthesizer}) async {
  await module.build();
  _noteConstructs(module);
  return LeanModel(module, synthesizer: synthesizer);
}

/// Co-simulates the sequential top of [model] under seeded random stimulus
/// on every input except [clk], returning the Lean checks for the trace.
///
/// The input named [reset], if any, is asserted for the first [resetCycles]
/// cycles and occasionally afterwards.
Future<String> leanRandomCosim(LeanModel model, Logic clk,
    {String? reset = 'reset',
    int cycles = 48,
    int resetCycles = 2,
    int seed = 1,
    bool fallingEdge = false}) {
  final rng = Random(seed);
  final names = leanStimulusInputs(model, clk);
  return leanCosimTrace(model, clk, (cycle) {
    for (final name in names) {
      final width = model.top.inputs[name]!.width;
      final value = name == reset
          ? LogicValue.ofInt(
              cycle < resetCycles || rng.nextInt(16) == 0 ? 1 : 0, width)
          : rng.nextLogicValue(width: width);
      model.driveInput(name, value);
    }
  }, cycles: cycles, fallingEdge: fallingEdge);
}

/// Every ROHD gate class that the Lean models must cover, with a test for
/// whether a module is an instance of it.
final Map<String, bool Function(Module)> leanGateClasses = {
  'NotGate': (m) => m is NotGate,
  'And2Gate': (m) => m is And2Gate,
  'Or2Gate': (m) => m is Or2Gate,
  'Xor2Gate': (m) => m is Xor2Gate,
  'AndUnary': (m) => m is AndUnary,
  'OrUnary': (m) => m is OrUnary,
  'XorUnary': (m) => m is XorUnary,
  'Add': (m) => m is Add,
  'Subtract': (m) => m is Subtract,
  'Multiply': (m) => m is Multiply,
  'Divide': (m) => m is Divide,
  'Modulo': (m) => m is Modulo,
  'Power': (m) => m is Power,
  'Equals': (m) => m is Equals,
  'NotEquals': (m) => m is NotEquals,
  'LessThan': (m) => m is LessThan,
  'LessThanOrEqual': (m) => m is LessThanOrEqual,
  'GreaterThan': (m) => m is GreaterThan,
  'GreaterThanOrEqual': (m) => m is GreaterThanOrEqual,
  'LShift': (m) => m is LShift,
  'RShift': (m) => m is RShift,
  'ARShift': (m) => m is ARShift,
  'Mux': (m) => m is Mux,
  'IndexGate': (m) => m is IndexGate,
  'BusSubset': (m) => m is BusSubset,
  'Concat': (m) => m is Concat,
  'ReplicationOp': (m) => m is ReplicationOp,
  'Passthrough': (m) => m is Passthrough,
};

/// The ROHD constructs that the structure tests must model between them.
const leanRequiredConstructs = {
  'Combinational',
  'Sequential',
  'FlipFlop',
  'FlipFlop (structured)',
  'Mux',
  'Mux (structured)',
  'Passthrough (structured)',
  'ConditionalAssign',
  'If',
  'ElseIf',
  'Else',
  'Case',
  'Case (unique)',
  'Case (priority)',
  'CaseZ',
  'ConditionalGroup',
  'structure assignment',
  'LogicStructure port',
  'LogicArray port',
  'TypedLogicArray port',
  'LogicEnum',
  'child module',
};
