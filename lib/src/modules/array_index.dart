// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// array_index.dart
// Type-preserving runtime selection of a flattened array element.
//
// 2026 December 2
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:rohd/src/signals/logic_structure_signature.dart';

/// Selects one configured array element with an unsigned runtime index.
///
/// The index follows [TypedLogicArray.arrayElements] order, with element zero
/// occupying the least-significant packed bits. The default constructor uses
/// flattened row-major indices; [ArrayIndex.matrix] uses separate row and
/// column indices, and [ArrayIndex.axes] supports any positive rank.
/// Unknown or out-of-range indices produce all X; a selected
/// element's X/Z bits are otherwise preserved.
///
/// Empty arrays, zero-width elements and indices too narrow to address every
/// element are rejected.
class ArrayIndex<T extends Logic> extends Module {
  /// The selected element, preserving its hardware type.
  T get selected => output('selected') as T;

  /// Creates a runtime selector for [array].
  ArrayIndex(TypedLogicArray<T, Object?> array, Logic index,
      {super.name = 'arrayIndex'})
      : super(
            definitionName: 'ArrayIndex_${logicStructureShapeSignature(array)}'
                '_I${index.width}') {
    final count = array.arrayElements.length;
    if (count == 0 || array.elementWidth == 0) {
      throw LogicConstructionException(
          'ArrayIndex requires nonempty, positive-width elements.');
    }
    if (BigInt.from(count) > (BigInt.one << index.width)) {
      throw LogicConstructionException(
          'ArrayIndex index is too narrow to address every element.');
    }
    array = addTypedInput('array', array);
    index = addInput('index', index, width: index.width);
    final result = cases<T>(index,
        {for (final (i, element) in array.arrayElements.indexed) i: element},
        defaultValue: LogicValue.filled(array.elementWidth, LogicValue.x));
    addTypedOutput('selected', result.cloneTyped) <= result;
  }

  /// Selects an element of a rank-two [array] using separate axis indices.
  ///
  /// Each index must address its entire axis. Unknown or out-of-range values
  /// on either axis produce all X. Bounds are checked independently: an
  /// invalid column never aliases an element in the next row. No finite-width
  /// multiplication or addition is used to flatten the indices.
  ArrayIndex.matrix(TypedLogicArray<T, Object?> array, Logic row, Logic column,
      {super.name = 'matrixIndex'})
      : super(
            definitionName: 'MatrixIndex_${logicStructureShapeSignature(array)}'
                '_R${row.width}_C${column.width}') {
    if (array.dimensions.length != 2 ||
        array.arrayElements.isEmpty ||
        array.elementWidth == 0) {
      throw LogicConstructionException(
          'ArrayIndex.matrix requires a nonempty rank-two array '
          'with positive-width elements.');
    }
    if (BigInt.from(array.dimensions[0]) > (BigInt.one << row.width) ||
        BigInt.from(array.dimensions[1]) > (BigInt.one << column.width)) {
      throw LogicConstructionException(
          'ArrayIndex.matrix index is too narrow to address its entire axis.');
    }
    array = addTypedInput('array', array);
    row = addInput('row', row, width: row.width);
    column = addInput('column', column, width: column.width);
    final invalid = LogicValue.filled(array.elementWidth, LogicValue.x);
    final cols = array.dimensions[1];
    final result = cases<T>(
        row,
        {
          for (var r = 0; r < array.dimensions[0]; r++)
            r: cases<T>(
                column,
                {
                  for (var c = 0; c < cols; c++)
                    c: array.arrayElements[r * cols + c]
                },
                defaultValue: invalid)
        },
        defaultValue: invalid);
    addTypedOutput('selected', result.cloneTyped) <= result;
  }

  /// Selects an element using one unsigned runtime index per array axis.
  ///
  /// [indices] follows [TypedLogicArray.dimensions] order. Every index must
  /// address its entire axis; unknown or out-of-range coordinates produce
  /// all X, without aliasing another axis or overflowing a packed offset.
  /// Selection uses nested cases, not finite-width offset arithmetic.
  ArrayIndex.axes(TypedLogicArray<T, Object?> array, List<Logic> indices,
      {super.name = 'axesIndex'})
      : super(
            definitionName: 'AxesIndex_${logicStructureShapeSignature(array)}'
                '_K${indices.map((index) => index.width).join("_")}') {
    final dimensions = array.dimensions;
    if (dimensions.isEmpty ||
        indices.length != dimensions.length ||
        array.arrayElements.isEmpty ||
        array.elementWidth == 0) {
      throw LogicConstructionException(
          'ArrayIndex.axes requires a nonempty positive-rank array with '
          'positive-width elements and exactly one index per axis.');
    }
    for (final (axis, index) in indices.indexed) {
      if (BigInt.from(dimensions[axis]) > (BigInt.one << index.width)) {
        throw LogicConstructionException(
            'ArrayIndex.axes index $axis is too narrow to address '
            'its entire axis.');
      }
    }
    array = addTypedInput('array', array);
    final ports = [
      for (final (axis, index) in indices.indexed)
        addInput('axis$axis', index, width: index.width)
    ];
    final strides = [
      for (var axis = 0; axis < dimensions.length; axis++)
        dimensions.skip(axis + 1).fold(1, (a, b) => a * b)
    ];
    final invalid = LogicValue.filled(array.elementWidth, LogicValue.x);
    T select(int axis, int offset) {
      if (axis == dimensions.length) {
        return array.arrayElements[offset];
      }
      return cases<T>(
          ports[axis],
          {
            for (var i = 0; i < dimensions[axis]; i++)
              i: select(axis + 1, offset + i * strides[axis])
          },
          defaultValue: invalid);
    }

    final result = select(0, 0);
    addTypedOutput('selected', result.cloneTyped) <= result;
  }
}
