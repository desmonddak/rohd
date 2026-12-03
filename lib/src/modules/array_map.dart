// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// array_map.dart
// Shape-preserving typed element-module composition.
//
// 2026 December 2
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:meta/meta.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/modules/operation_utils.dart';
import 'package:rohd/src/signals/logic_structure_signature.dart';

/// Applies a single-input, single-output module to each configured element.
///
/// The result preserves the array's type and layout. Each [elementModules]
/// entry owns its input/output ports; the builder must connect its only input
/// directly to the supplied element and return an output of the same type.
///
/// Symbolic Lean lowering additionally requires identical stateless kernels,
/// including their generated dependency definitions and symbolic child
/// arguments, at every position. It does not certify arbitrary
/// position-dependent Dart callbacks or stateful maps.
class ArrayMap<T extends Logic> extends Module {
  final List<Module> _elementModules = [];

  /// The constructed kernels, in configured array-element order.
  @internal
  List<Module> get elementModules => List.unmodifiable(_elementModules);

  /// The mapped array, retaining the input's configured element type.
  TypedLogicArray<T, Object?> get mapped =>
      output('mapped') as TypedLogicArray<T, Object?>;

  /// Constructs one kernel per element using [elementBuilder].
  ArrayMap(TypedLogicArray<T, Object?> array, Module Function(T) elementBuilder,
      {super.name = 'arrayMap'})
      : super(
            definitionName: 'ArrayMap_${logicStructureShapeSignature(array)}') {
    if (array.arrayElements.isEmpty || array.elementWidth == 0) {
      throw LogicConstructionException(
          'ArrayMap requires nonempty, positive-width elements.');
    }
    array = addTypedInput('array', array);
    final result = addTypedOutput('mapped', array.clone);
    for (final (i, element) in array.arrayElements.indexed) {
      final kernel = elementBuilder(element);
      if (kernel.inputs.length != 1 ||
          kernel.outputs.length != 1 ||
          kernel.inOuts.isNotEmpty) {
        throw LogicConstructionException(
            'ArrayMap kernels require exactly one input and one output.');
      }
      final input = kernel.inputs.values.single;
      final output = kernel.outputs.values.single;
      validateOperationSource(element, input, operation: 'ArrayMap input');
      validateOperationSource(output, result.arrayElements[i],
          operation: 'ArrayMap output');
      final inputs = input is LogicStructure ? input.leafElements : [input];
      final sources =
          element is LogicStructure ? element.leafElements : [element];
      if (inputs.length != sources.length ||
          inputs.indexed
              .any((e) => !identical(e.$2.srcConnection, sources[e.$1]))) {
        throw LogicConstructionException(
            'ArrayMap kernel input must connect directly to its element.');
      }
      result.arrayElements[i] <= output;
      _elementModules.add(kernel);
    }
  }
}
