// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// array_index_test.dart
// Runtime array selection construction and type preservation.
//
// 2026 December 2
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

class _Payload extends LogicStructure {
  Logic get data => elements[0];
  Logic get flag => elements[1];

  _Payload({String? name})
      : super([Logic(name: 'data', width: 3), Logic(name: 'flag')],
            name: name ?? 'payload');

  @override
  _Payload clone({String? name}) => _Payload(name: name);
}

class _SelectorHarness extends Module {
  _Payload get selected => output('selected') as _Payload;

  _SelectorHarness(TypedLogicArray<_Payload, LogicValue> array, Logic index)
      : super(definitionName: 'SelectorHarness') {
    array = addTypedInput('array', array);
    index = addInput('index', index);
    final child = ArrayIndex<_Payload>(array, index);
    addTypedOutput('selected', _Payload.new) <= child.selected;
  }
}

class _MatrixSelectorHarness extends Module {
  _Payload get selected => output('selected') as _Payload;

  _MatrixSelectorHarness(
      TypedLogicArray<_Payload, LogicValue> array, Logic row, Logic column)
      : super(definitionName: 'MatrixSelectorHarness') {
    array = addTypedInput('array', array);
    row = addInput('row', row, width: row.width);
    column = addInput('column', column, width: column.width);
    final child = ArrayIndex<_Payload>.matrix(array, row, column);
    addTypedOutput('selected', _Payload.new) <= child.selected;
  }
}

class _AxesSelectorHarness extends Module {
  _Payload get selected => output('selected') as _Payload;

  _AxesSelectorHarness(
      TypedLogicArray<_Payload, LogicValue> array, List<Logic> indices)
      : super(
            definitionName: 'AxesSelector_D${array.dimensions.join("_")}'
                '_K${indices.map((index) => index.width).join("_")}') {
    array = addTypedInput('array', array);
    final ports = [
      for (final (axis, index) in indices.indexed)
        addInput('axis$axis', index, width: index.width)
    ];
    final child = ArrayIndex<_Payload>.axes(array, ports);
    addTypedOutput('selected', _Payload.new) <= child.selected;
  }
}

void main() {
  tearDown(Simulator.reset);

  // Mixed ranks and singleton axes expose stride errors. Check every valid
  // coordinate before poisoning each axis independently with X/Z or overflow.
  test('per-axis selection preserves typed payloads through arbitrary ranks',
      () async {
    for (final dimensions in [
      [3],
      [2, 3],
      [2, 1, 3],
      [2, 1, 3, 2]
    ]) {
      final array =
          TypedLogicArray<_Payload, LogicValue>(dimensions, _Payload.new);
      final indices = [
        for (final size in dimensions) Logic(width: size.bitLength)
      ];
      final dut = _AxesSelectorHarness(array, indices);
      await dut.build();
      for (final (i, element) in array.arrayElements.indexed) {
        element.put(i + 1);
      }
      for (var i = 0; i < array.arrayElements.length; i++) {
        var remainder = i;
        for (var axis = dimensions.length - 1; axis >= 0; axis--) {
          indices[axis].put(remainder % dimensions[axis]);
          remainder ~/= dimensions[axis];
        }
        expect(dut.selected.value, LogicValue.ofInt(i + 1, 4),
            reason: 'shape=$dimensions element=$i');
      }
      for (final index in indices) {
        index.put(0);
      }
      array.arrayElements.first.put(LogicValue.ofString('z1x0'));
      expect(dut.selected.value, LogicValue.ofString('z1x0'));
      for (final (axis, index) in indices.indexed) {
        for (final invalid in [
          LogicValue.ofInt(dimensions[axis], index.width),
          LogicValue.filled(index.width, LogicValue.x),
          LogicValue.filled(index.width, LogicValue.z)
        ]) {
          index.put(invalid);
          expect(dut.selected.value, LogicValue.filled(4, LogicValue.x),
              reason: 'shape=$dimensions axis=$axis invalid=$invalid');
        }
        index.put(0);
      }
      expect(dut.dumpSystemVerilog(), contains('case'));
      await Simulator.reset();
    }
  });

  // Matching total capacity cannot compensate for one undersized axis.
  test('per-axis selection rejects rank shape and capacity mismatches', () {
    for (final count in [0, 2, 4]) {
      expect(
          () => ArrayIndex<Logic>.axes(LogicArray([2, 3, 2], 8),
              [for (var i = 0; i < count; i++) Logic(width: 2)]),
          throwsA(isA<LogicConstructionException>()));
    }
    for (var badAxis = 0; badAxis < 3; badAxis++) {
      expect(
          () => ArrayIndex<Logic>.axes(LogicArray([3, 3, 3], 8), [
                for (var axis = 0; axis < 3; axis++)
                  Logic(width: axis == badAxis ? 1 : 4)
              ]),
          throwsA(isA<LogicConstructionException>()));
    }
    for (final array in [
      LogicArray([0, 2, 3], 8),
      LogicArray([2, 2, 2], 0)
    ]) {
      expect(() => ArrayIndex<Logic>.axes(array, [Logic(), Logic(), Logic()]),
          throwsA(isA<LogicConstructionException>()));
    }
    expect(
        ArrayIndex<Logic>.axes(
            LogicArray([1, 2, 4], 8), [Logic(), Logic(), Logic(width: 2)]),
        isA<ArrayIndex<Logic>>());
  });

  // Distinct payloads expose row/column swaps. Invalid columns must not
  // spill into the next row; invalid axes poison even an all-known payload.
  test('matrix selection preserves typed payloads and independent bounds',
      () async {
    final array = TypedLogicArray<_Payload, LogicValue>([2, 3], _Payload.new);
    final row = Logic(width: 2);
    final column = Logic(width: 2);
    final dut = _MatrixSelectorHarness(array, row, column);
    await dut.build();
    for (final (i, element) in array.arrayElements.indexed) {
      element.put(i + 1);
    }
    for (var r = 0; r < 4; r++) {
      row.put(r);
      for (var c = 0; c < 4; c++) {
        column.put(c);
        expect(
            dut.selected.value,
            r < 2 && c < 3
                ? LogicValue.ofInt(r * 3 + c + 1, 4)
                : LogicValue.x.replicate(4),
            reason: 'row=$r column=$c');
      }
    }
    row.put(1);
    column.put(2);
    array.arrayElements.last.put(LogicValue.ofString('z1x0'));
    expect(dut.selected.value, LogicValue.ofString('z1x0'));
    column.put(LogicValue.ofString('0x'));
    expect(dut.selected.value, LogicValue.x.replicate(4));
    column.put(0);
    row.put(LogicValue.ofString('z0'));
    expect(dut.selected.value, LogicValue.x.replicate(4));
    expect(dut.dumpSystemVerilog(), contains('case'));
  });

  // Validate each axis separately, including singleton and power-of-two
  // dimensions; accepting the total capacity alone would be insufficient.
  test('matrix selection rejects wrong rank and inadequate axis capacity', () {
    for (final dimensions in [
      [3],
      [1, 1, 1],
      [0, 2]
    ]) {
      expect(
          () => ArrayIndex<Logic>.matrix(
              LogicArray(dimensions, 8), Logic(), Logic()),
          throwsA(isA<LogicConstructionException>()));
    }
    expect(
        () => ArrayIndex<Logic>.matrix(LogicArray([2, 2], 0), Logic(), Logic()),
        throwsA(isA<LogicConstructionException>()));
    for (final (rows, cols) in [(3, 2), (2, 3)]) {
      expect(
          () => ArrayIndex<Logic>.matrix(
              LogicArray([rows, cols], 8), Logic(), Logic()),
          throwsA(isA<LogicConstructionException>()));
    }
    expect(ArrayIndex<Logic>.matrix(LogicArray([2, 2], 8), Logic(), Logic()),
        isA<ArrayIndex<Logic>>());
    expect(ArrayIndex<Logic>.matrix(LogicArray([1, 1], 8), Logic(), Logic()),
        isA<ArrayIndex<Logic>>());
  });

  // Root and parent-owned typed ports keep the concrete field API and carry
  // payload invalid bits without confusing them with an invalid address.
  test('preserves typed fields and raw rails across a parent boundary',
      () async {
    final array = TypedLogicArray<_Payload, LogicValue>([2], _Payload.new);
    final index = Logic();
    final dut = _SelectorHarness(array, index);
    await dut.build();
    array.arrayElements[0].put(LogicValue.ofString('z1x0'));
    array.arrayElements[1].put(LogicValue.ofString('1zx1'));
    for (var i = 0; i < 2; i++) {
      index.put(i);
      expect(dut.selected.data.value, array.arrayElements[i].data.value);
      expect(dut.selected.flag.value, array.arrayElements[i].flag.value);
    }
    index.put(LogicValue.x);
    expect(dut.selected.value, LogicValue.x.replicate(4));
  });

  // Cardinalities at and above powers of two distinguish index capacity
  // from a count that must also represent the full cardinality.
  test('selects every scalar element and poisons exceptional addresses',
      () async {
    for (final count in [1, 2, 3, 4, 5]) {
      final array = LogicArray([count], 8);
      final index = Logic(width: count.bitLength);
      final dut = ArrayIndex<Logic>(array, index);
      await dut.build();
      for (final (i, element) in array.arrayElements.indexed) {
        element.put(i + 10);
      }
      for (var i = 0; i < 1 << index.width; i++) {
        index.put(i);
        expect(
            dut.selected.value,
            i < count
                ? LogicValue.ofInt(i + 10, 8)
                : LogicValue.x.replicate(8));
      }
      index.put(LogicValue.filled(index.width, LogicValue.z));
      expect(dut.selected.value, LogicValue.x.replicate(8));
      await Simulator.reset();
    }
  });

  // Bad arrays/undersized addresses must fail before building duplicate,
  // truncated case labels. A full power-of-two address space is legal.
  test('rejects empty zero-width and unaddressable arrays', () {
    expect(() => ArrayIndex<Logic>(LogicArray([0], 8), Logic()),
        throwsA(isA<LogicConstructionException>()));
    expect(() => ArrayIndex<Logic>(LogicArray([2], 0), Logic()),
        throwsA(isA<LogicConstructionException>()));
    expect(() => ArrayIndex<Logic>(LogicArray([3], 8), Logic()),
        throwsA(isA<LogicConstructionException>()));
    expect(ArrayIndex<Logic>(LogicArray([4], 8), Logic(width: 2)),
        isA<ArrayIndex<Logic>>());
  });
}
