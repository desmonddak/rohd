// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_array_axes_test.dart
// Symbolic arbitrary-axis runtime selection and independent raw replay.
//
// 2026 December 2
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

const _w = LeanWidthExpr.parameter('W');
const _v = LeanWidthExpr.parameter('V');

class _Entry extends LogicStructure {
  final int w;
  final int v;
  Logic get data => elements[0];
  Logic get tag => elements[1];

  _Entry(this.w, this.v, {String? name})
      : super([Logic(name: 'data', width: w), Logic(name: 'tag', width: v)],
            name: name ?? 'entry');

  @override
  _Entry clone({String? name}) => _Entry(w, v, name: name);
}

typedef _Tensor = TypedLogicArray<_Entry, LogicValue>;

class _Harness extends Module {
  late final ArrayIndex<_Entry> child;

  _Harness(_Tensor array, List<Logic> indices)
      : super(
            definitionName: 'AxesHarness_D${array.dimensions.join("_")}'
                '_W${array.arrayElements.first.w}'
                '_V${array.arrayElements.first.v}'
                '_K${indices.map((index) => index.width).join("_")}') {
    array = addTypedInput('array', array);
    final ports = [
      for (final (axis, index) in indices.indexed)
        addInput('axis$axis', index, width: index.width)
    ];
    child = ArrayIndex<_Entry>.axes(array, ports);
    addTypedOutput('selected', array.arrayElements.first.clone) <=
        child.selected;
  }
}

LeanParameterization? _parameters(Module module) {
  if (module is! _Harness && module is! ArrayIndex<_Entry>) {
    return null;
  }
  final array = module.input('array') as _Tensor;
  final selected = module.output('selected') as _Entry;
  final rank = array.dimensions.length;
  final arguments = {
    for (var axis = 0; axis < rank; axis++)
      'D$axis': LeanWidthExpr.parameter('D$axis'),
    'W': _w,
    'V': _v,
    for (var axis = 0; axis < rank; axis++)
      'K$axis': LeanWidthExpr.parameter('K$axis')
  };
  return LeanParameterization(values: {
    for (var axis = 0; axis < rank; axis++) 'D$axis': array.dimensions[axis],
    'W': selected.w,
    'V': selected.v,
    for (var axis = 0; axis < rank; axis++)
      'K$axis': module.input('axis$axis').width
  }, widths: {
    for (final element in array.arrayElements) ...{
      element.data: _w,
      element.tag: _v
    },
    selected.data: _w,
    selected.tag: _v,
    for (var axis = 0; axis < rank; axis++)
      module.input('axis$axis'): arguments['K$axis']!
  }, arrayDimensions: {
    array: [for (var axis = 0; axis < rank; axis++) arguments['D$axis']!]
  }, children: {
    if (module is _Harness) module.child: arguments
  });
}

String _binding(LeanModel model, int rank, {required bool fourState}) {
  final t = model.topName;
  final dimensions = [for (var axis = 0; axis < rank; axis++) 'D$axis'];
  final names = [
    ...dimensions,
    'W',
    'V',
    for (var axis = 0; axis < rank; axis++) 'K$axis'
  ];
  final parameters = names.join(' ');
  final ty = fourState ? 'LV' : 'BitVec';
  final binders = [
    for (var axis = 0; axis < rank; axis++) '(axis$axis : $ty K$axis)'
  ].join(' ');
  final inputs =
      [for (var axis = 0; axis < rank; axis++) 'axis$axis'].join(' ');
  final axes = List.generate(rank, (axis) {
    final value = fourState ? 'axis$axis.val' : 'axis$axis';
    final known = fourState ? 'axis$axis.known' : 'true';
    return '⟨D$axis, $value.toNat, $known⟩';
  }).join(', ');
  final coordinates = '[$axes]';
  final width = model.topDefinition.result.widthExpressionOf('array');
  final unfold = model.unfoldNames.join(', ');
  final regions = model.definitions
      .where((definition) => definition.result.hasExplicitParameters)
      .map((definition) => '${definition.name}.Valid')
      .join(', ');
  final conditions = [
    for (final name in names) '0 < $name',
    for (var axis = 0; axis < rank; axis++) 'D$axis ≤ 2 ^ K$axis'
  ];
  final hypotheses =
      [for (var i = 0; i < conditions.length; i++) 'h$i'].join(', ');
  var positive = '(show 0 < V + W by omega)';
  for (var axis = rank - 1; axis >= 0; axis--) {
    positive = '(Nat.mul_pos h$axis $positive)';
  }
  return '''
theorem ${t}_region {$parameters : Nat} :
    $t.Valid $parameters ↔ ${conditions.join(' ∧ ')} := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨$hypotheses⟩
    have hp := $positive
    simp only [$regions]
    omega

theorem ${t}_binding {$parameters : Nat} (array : $ty $width) $binders :
    ($t array $inputs).selected =
      Spec.axesIndex${fourState ? 'Four' : ''} (w := V + W) $coordinates array := by
  simp [$unfold]

theorem ${t}_selected {$parameters : Nat} (array : $ty $width) $binders
    (valid : Spec.ArrayAxes.${fourState ? 'Safe' : 'Bounded'} $coordinates) :
    ($t array $inputs).selected =
      ${fourState ? 'LV.extract' : "BitVec.extractLsb'"}
        (Spec.ArrayAxes.offset $coordinates * (V + W)) (V + W) array := by
  rw [${t}_binding]
  simp [Spec.axesIndex${fourState ? 'Four' : ''}, valid]

theorem ${t}_extent {$parameters : Nat} $binders
    (valid : Spec.ArrayAxes.Bounded $coordinates) :
    Spec.ArrayAxes.offset $coordinates * (V + W) + (V + W) ≤ $width := by
  simpa [Spec.ArrayAxes.count, Nat.mul_assoc] using
    Spec.ArrayAxes.extent $coordinates valid (V + W)
${fourState ? '''
theorem ${t}_invalid {$parameters : Nat} (array : LV $width) $binders
    (invalid : ∃ axis ∈ ($coordinates : List Spec.ArrayAxes.Axis),
      axis.known = false ∨ axis.size ≤ axis.index) :
    ($t array $inputs).selected = LV.allX (V + W) := by
  rw [${t}_binding]
  exact Spec.axesIndexFour_invalid _ array invalid
#kernel_checked ${t}_invalid
''' : ''}
#kernel_checked ${t}_region
#kernel_checked ${t}_binding
#kernel_checked ${t}_selected
#kernel_checked ${t}_extent
#kernel_checked Spec.ArrayAxes.offset_lt
#kernel_checked Spec.ArrayAxes.exceptional_iff
#kernel_checked Spec.axesIndex_typed
#kernel_checked Spec.axesIndexFour_ofBV
#kernel_checked Spec.axesIndex_matrix
#kernel_checked Spec.axesIndexFour_matrix
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Each elaborated rank quantifies over every dimension, field width and
  // independent index width; the underlying specification quantifies over rank.
  test('per-axis selectors bind symbolic dimensions widths and exact regions',
      () async {
    final checks = LeanChecks();
    for (final dimensions in [
      [3],
      [2, 3],
      [2, 1, 3],
      [2, 1, 3, 2]
    ]) {
      for (final fourState in [false, true]) {
        for (final nested in [false, true]) {
          final array =
              _Tensor(dimensions, ({name}) => _Entry(3, 2, name: name));
          final indices = [
            for (final dimension in dimensions)
              Logic(width: dimension.bitLength)
          ];
          final dut = nested
              ? _Harness(array, indices)
              : ArrayIndex<_Entry>.axes(array, indices);
          final model = await leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  fourState: fourState,
                  invalidConstantsAsZero: !fourState,
                  parameterization: _parameters));
          checks.add(
              model, _binding(model, dimensions.length, fourState: fourState),
              imports: const ['Rohd.Spec.ArrayIndex']);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // Widths above the host integer size expose accidental address truncation;
  // independent per-axis exceptions must never alias a legal packed offset.
  test('per-axis selectors replay raw rails and wide independent addresses',
      () async {
    final checks = LeanChecks();
    for (final (dimensions, w, v, widths) in [
      ([3], 1, 2, [2]),
      ([2, 3], 8, 3, [2, 2]),
      ([2, 3, 2], 65, 7, [65, 66, 2]),
      ([2, 1, 3, 2], 8, 3, [2, 1, 2, 2])
    ]) {
      for (final nested in [false, true]) {
        final rank = dimensions.length;
        final array = _Tensor(dimensions, ({name}) => _Entry(w, v, name: name));
        final indices = [for (final width in widths) Logic(width: width)];
        final dut = nested
            ? _Harness(array, indices)
            : ArrayIndex<_Entry>.axes(array, indices);
        final model = await leanModelOf(dut,
            synthesizer: LeanSynthesizer(
                fourState: true, parameterization: _parameters));
        final count = array.arrayElements.length;
        final states = [
          LogicValue.zero,
          LogicValue.one,
          LogicValue.x,
          LogicValue.z
        ];
        final known = [
          for (var i = 0; i < count; i++)
            [
              LogicValue.ofBigInt(
                  BigInt.from(i + 1) & ((BigInt.one << w) - BigInt.one), w),
              LogicValue.ofBigInt(
                  BigInt.from(i + 2) & ((BigInt.one << v) - BigInt.one), v)
            ].rconcat()
        ].rconcat();
        final raw = [
          for (var i = 0; i < count; i++)
            [
              for (var bit = 0; bit < w + v; bit++)
                states[(i + bit) % states.length]
            ].rconcat()
        ].rconcat();
        final inputs = <Map<String, LogicValue>>[];
        final expected = <LogicValue>[];
        void vector(LogicValue data, List<LogicValue> coordinates,
            LogicValue selected) {
          inputs.add({
            'array': data,
            for (var axis = 0; axis < rank; axis++)
              'axis$axis': coordinates[axis]
          });
          expected.add(selected);
        }

        for (final data in [known, raw]) {
          for (var linear = 0; linear < count; linear++) {
            var remainder = linear;
            final coordinates = List<int>.filled(rank, 0);
            for (var axis = rank - 1; axis >= 0; axis--) {
              coordinates[axis] = remainder % dimensions[axis];
              remainder ~/= dimensions[axis];
            }
            vector(
                data,
                [
                  for (var axis = 0; axis < rank; axis++)
                    LogicValue.ofInt(coordinates[axis], widths[axis])
                ],
                data.getRange(linear * (w + v), (linear + 1) * (w + v)));
          }
          for (var axis = 0; axis < rank; axis++) {
            for (final invalid in [
              for (final number in {
                BigInt.from(dimensions[axis]),
                BigInt.one << (widths[axis] - 1)
              })
                if (number >= BigInt.from(dimensions[axis]))
                  LogicValue.ofBigInt(number, widths[axis]),
              LogicValue.filled(widths[axis], LogicValue.x),
              LogicValue.filled(widths[axis], LogicValue.z)
            ]) {
              vector(
                  data,
                  [
                    for (var coordinate = 0; coordinate < rank; coordinate++)
                      if (coordinate == axis)
                        invalid
                      else
                        LogicValue.ofInt(0, widths[coordinate])
                  ],
                  LogicValue.filled(w + v, LogicValue.x));
            }
          }
        }
        final rtl = systemVerilogFourState(dut, inputs);
        if (rtl == null) {
          markTestSkipped('Icarus Verilog (iverilog) not found.');
          return;
        }
        for (final (j, input) in inputs.indexed) {
          for (final port in input.entries) {
            dut.input(port.key).put(port.value);
          }
          final reason = 'shape=$dimensions widths=$widths nested=$nested'
              ' vector=$j';
          expect(dut.output('selected').value, expected[j], reason: reason);
          expect(rtl[j]['selected'], expected[j], reason: reason);
          model.addVector(input, rtl[j]);
        }
        checks.add(model, model.vectorGuards(),
            imports: const ['Rohd.Spec.ArrayIndex']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Real hardware returns X, so the two-state zero abstraction stays opt-in
  // for the arbitrary-axis API just as it does for flat/matrix selection.
  test('per-axis selectors require explicit invalid-result abstraction',
      () async {
    await expectLater(
        leanModelOf(
            ArrayIndex<_Entry>.axes(
                _Tensor([1, 1, 1], ({name}) => _Entry(1, 1, name: name)),
                [Logic(), Logic(), Logic()]),
            synthesizer: LeanSynthesizer(parameterization: _parameters)),
        throwsA(isA<LeanSynthesisException>()));
  });

  // An overflowing middle coordinate would alias a legal outer coordinate
  // under unguarded flattening. Check the actual hardware rejects that claim.
  test('per-axis selectors reject cross-axis aliasing', () async {
    final model = await leanModelOf(
        ArrayIndex<_Entry>.axes(
            _Tensor([2, 3, 2], ({name}) => _Entry(1, 1, name: name)),
            [Logic(), Logic(width: 2), Logic()]),
        synthesizer: LeanSynthesizer(fourState: true));
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_middle_axis_alias :
    let array := LV.ofBV (1#24 <<< 12)
    ($t array (LV.ofBV 0#1) (LV.ofBV 3#2) (LV.ofBV 0#1)).selected =
      LV.extract 12 2 array := by
  decide
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('decide'));
    expect(result.output, isNot(contains('failed to synthesize')));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });
}
