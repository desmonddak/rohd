// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// array_map_test.dart
// Runtime shape-preserving element-module composition.
//
// 2026 December 2
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

class _Invert extends Module {
  Logic get out => output('out');

  _Invert(Logic input) : super(definitionName: 'Invert_W${input.width}') {
    input = addInput('dataIn', input, width: input.width);
    addOutput('out', width: input.width) <= ~input;
  }
}

class _Harness extends Module {
  LogicArray get mapped => output('mapped') as LogicArray;

  _Harness(LogicArray input) : super(definitionName: 'MapHarness') {
    input = addTypedInput('dataIn', input);
    final child = ArrayMap<Logic>(input, _Invert.new);
    addTypedOutput('mapped', input.clone) <= child.mapped;
  }
}

void main() {
  tearDown(Simulator.reset);

  // A parent build exercises both typed boundaries and row-major element
  // order. Mapping NOT must not normalize away invalid payload bits.
  test('maps scalar kernels through nested array boundaries', () async {
    final input = LogicArray([2, 3], 8);
    final dut = _Harness(input);
    await dut.build();
    for (final (i, element) in input.arrayElements.indexed) {
      element.put(i * 7);
    }
    for (final (i, element) in dut.mapped.arrayElements.indexed) {
      expect(element.value, ~input.arrayElements[i].value);
    }
    input.arrayElements.last.put(LogicValue.filled(8, LogicValue.z));
    expect(dut.mapped.arrayElements.last.value, LogicValue.x.replicate(8));
    expect(dut.dumpSystemVerilog(), contains('module'));
  });

  // A kernel wired to some external source is not an element-local map.
  test('rejects empty arrays and miswired kernel inputs', () {
    expect(() => ArrayMap<Logic>(LogicArray([0], 8), _Invert.new),
        throwsA(isA<LogicConstructionException>()));
    expect(
        () => ArrayMap<Logic>(
            LogicArray([2], 8), (_) => _Invert(Logic(width: 8))),
        throwsA(isA<LogicConstructionException>()));
  });
}
