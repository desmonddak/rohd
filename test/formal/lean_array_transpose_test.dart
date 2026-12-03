// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_array_transpose_test.dart
// Checked symbolic transposes of existing typed-array hardware.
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

const _r = LeanWidthExpr.parameter('R');
const _c = LeanWidthExpr.parameter('C');
const _w = LeanWidthExpr.parameter('W');
const _v = LeanWidthExpr.parameter('V');

class _Entry extends LogicStructure {
  final int w;
  final int v;
  _Entry(this.w, this.v, {String? name})
      : super([Logic(name: 'data', width: w), Logic(name: 'tag', width: v)],
            name: name ?? 'entry');

  @override
  _Entry clone({String? name}) => _Entry(w, v, name: name);
}

typedef _Matrix = TypedLogicArray<_Entry, LogicValue>;

class _Transpose extends Module {
  _Transpose(_Matrix array, {bool wrongWiring = false})
      : super(
            definitionName: 'Transpose_D${array.dimensions.join("_")}'
                '_W${array.elementWidth}_$wrongWiring') {
    array = addTypedInput('array', array);
    final view = array.transpose();
    final transposed = addTypedOutput('transposed', view.clone);
    transposed <= (wrongWiring ? array : view);
    final back = transposed.transpose();
    addTypedOutput('roundtrip', back.clone) <= back;
  }
}

class _Harness extends Module {
  late final _Transpose child;

  _Harness(_Matrix array) : super(definitionName: 'TransposeHarness') {
    array = addTypedInput('array', array);
    child = _Transpose(array);
    final transposed = child.output('transposed') as _Matrix;
    addTypedOutput('transposed', transposed.clone) <= transposed;
    addTypedOutput('roundtrip', array.clone) <= child.output('roundtrip');
  }
}

Map<Logic, LeanWidthExpr> _widths(_Matrix array) => {
      for (final element in array.arrayElements) ...{
        element.elements[0]: _w,
        element.elements[1]: _v
      }
    };

LeanParameterization? _parameters(Module module) {
  if (module is! _Transpose && module is! _Harness) {
    return null;
  }
  final array = module.input('array') as _Matrix;
  final transposed = module.output('transposed') as _Matrix;
  final roundtrip = module.output('roundtrip') as _Matrix;
  return LeanParameterization(values: {
    'R': array.dimensions[0],
    'C': array.dimensions[1],
    'W': array.arrayElements.first.w,
    'V': array.arrayElements.first.v
  }, widths: {
    for (final port in [array, transposed, roundtrip]) ..._widths(port)
  }, arrayDimensions: {
    array: [_r, _c],
    transposed: [_c, _r],
    roundtrip: [_r, _c]
  }, arrayTransposes: {
    if (module is _Transpose) ...{transposed: array, roundtrip: transposed}
  }, children: {
    if (module is _Harness) module.child: {'R': _r, 'C': _c, 'W': _w, 'V': _v}
  });
}

String _binding(LeanModel model, {required bool fourState}) {
  final t = model.topName;
  final ty = fourState ? 'LV' : 'BitVec';
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final unfold = model.unfoldNames.join(', ');
  return '''
theorem ${t}_transpose_region {R C W V : Nat} :
    $t.Valid R C W V ↔ 0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨hr, hc, hw, hv⟩
    have hs : 0 < V + W := by omega
    have hp := Nat.mul_pos hr (Nat.mul_pos hc hs)
    have hp' := Nat.mul_pos hc (Nat.mul_pos hr hs)
    simp only [$regions]
    omega

theorem ${t}_transpose_binding {R C W V : Nat}
    (array : $ty (R * (C * (V + W)))) :
    ($t array).transposed =
      Spec.transposeFields${fourState ? 'Four' : ''} R C array ∧
      ($t array).roundtrip = array := by
  simp [$unfold, Spec.transposeFields${fourState ? 'Four' : ''}_involutive]
#kernel_checked ${t}_transpose_region
#kernel_checked ${t}_transpose_binding

theorem ${t}_transpose_element {R C W V : Nat}
    (array : $ty (R * (C * (V + W)))) (r : Fin R) (c : Fin C) :
    ${fourState ? 'LV.extract' : "BitVec.extractLsb'"} (r.val * (V + W)) (V + W)
      (${fourState ? 'LV.extract' : "BitVec.extractLsb'"} (c.val * (R * (V + W))) (R * (V + W))
        ($t array).transposed) =
    ${fourState ? 'LV.extract' : "BitVec.extractLsb'"} (c.val * (V + W)) (V + W)
      (${fourState ? 'LV.extract' : "BitVec.extractLsb'"} (r.val * (C * (V + W))) (C * (V + W)) array) := by
  rw [(${t}_transpose_binding array).1]
${fourState ? '  exact Spec.transposeFieldsFour_at array r c' : '''
  simpa only [Spec.unpackFields_at] using Spec.transposeFields_at array r c
'''}
#kernel_checked ${t}_transpose_element
#kernel_checked Spec.transposeFields_typed
${fourState ? '' : '''
theorem ${t}_transpose_typed {R C W V : Nat}
    (array : BitVec (R * (C * (V + W)))) (r : Fin R) (c : Fin C) :
    (Spec.PackedLayout.array C (.array R (.pair (.bits W) (.bits V)))).decode
      ($t array).transposed c r =
    (Spec.PackedLayout.array R (.array C (.pair (.bits W) (.bits V)))).decode
      array r c := by
  have h := congrArg
    (fun bits => (Spec.PackedLayout.pair (.bits W) (.bits V)).decode bits)
    (${t}_transpose_element array r c)
  simpa only [Spec.PackedLayout.decode, Spec.PackedLayout.width,
    Spec.unpackFields_at] using h
#kernel_checked ${t}_transpose_typed
'''}
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Both axes and both fields remain independent, including in the composed
  // round trip. Payload invalidity is never restricted in dual-rail proofs.
  test('symbolic transpose binds placement and double-transpose identity',
      () async {
    final checks = LeanChecks();
    for (final fourState in [false, true]) {
      for (final nested in [false, true]) {
        final array = _Matrix([2, 3], ({name}) => _Entry(8, 3, name: name));
        final model = await leanModelOf(
            nested ? _Harness(array) : _Transpose(array),
            synthesizer: LeanSynthesizer(
                fourState: fourState, parameterization: _parameters));
        checks.add(model, _binding(model, fourState: fourState),
            imports: const ['Rohd.Spec.ArrayTranspose']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Unique known values catch permutations, while raw four-state patterns
  // verify that transpose is a wire operation, not a value normalization.
  test('symbolic transpose replays nonsquare shapes wide fields and raw rails',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      for (final (rows, cols, w, v) in [
        (1, 1, 1, 2),
        (1, 3, 8, 3),
        (2, 3, 8, 3),
        (3, 2, 65, 7)
      ]) {
        final array =
            _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name));
        final dut = nested ? _Harness(array) : _Transpose(array);
        final model = await leanModelOf(dut,
            synthesizer: LeanSynthesizer(
                fourState: true, parameterization: _parameters));
        final events = <Map<String, LogicValue>>[];
        final expected = <Map<String, LogicValue>>[];
        final states = [
          LogicValue.zero,
          LogicValue.one,
          LogicValue.x,
          LogicValue.z
        ];
        for (var seed = 0; seed < 5; seed++) {
          final values = [
            for (var i = 0; i < rows * cols; i++)
              if (seed == 4)
                LogicValue.ofBigInt(BigInt.from(i + 1), w + v)
              else
                [
                  LogicValue.filled(w, states[(seed + i) % 4]),
                  LogicValue.filled(v, states[(seed + i + 1) % 4])
                ].rconcat()
          ];
          final transposed = [
            for (var c = 0; c < cols; c++)
              for (var r = 0; r < rows; r++) values[r * cols + c]
          ].rconcat();
          events.add({'array': values.rconcat()});
          expected
              .add({'transposed': transposed, 'roundtrip': values.rconcat()});
        }
        final rtl = systemVerilogFourState(dut, events);
        if (rtl == null) {
          markTestSkipped('Icarus Verilog (iverilog) not found.');
          return;
        }
        expect(rtl, expected);
        expect(await rohdEventTrace(dut, events), expected);
        for (final (i, input) in events.indexed) {
          model.addVector(input, rtl[i]);
        }
        checks.add(model, model.vectorGuards());
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Square seeds cannot justify symbolic axis equality. All annotations must
  // correspond to actual reachable, correctly wired rank-two arrays.
  test('symbolic transpose rejects wiring dimension rank and unused errors',
      () async {
    for (final failure in ['wiring', 'dimensions', 'rank', 'unused']) {
      final dut = _Transpose(
          _Matrix([2, 2], ({name}) => _Entry(8, 8, name: name)),
          wrongWiring: failure == 'wiring');
      LeanParameterization? parameters(Module module) {
        final base = _parameters(module);
        if (!identical(module, dut)) {
          return base;
        }
        final target = dut.output('transposed') as _Matrix;
        return LeanParameterization(
            values: base!.values,
            widths: base.widths,
            arrayDimensions: {
              ...base.arrayDimensions,
              if (failure == 'dimensions') target: [_r, _c]
            },
            arrayTransposes: {
              ...base.arrayTransposes,
              if (failure == 'rank')
                target: _Matrix([4], ({name}) => _Entry(8, 8, name: name)),
              if (failure == 'unused')
                _Matrix([2, 2], ({name}) => _Entry(8, 8, name: name)):
                    dut.input('array') as _Matrix
            });
      }

      final message = switch (failure) {
        'wiring' => 'incorrect element wiring',
        'dimensions' => 'swapped dimensions',
        'rank' => 'rank-two',
        _ => 'not in this model'
      };
      await expectLater(
          leanModelOf(dut,
              synthesizer: LeanSynthesizer(parameterization: parameters)),
          throwsA(isA<LeanSynthesisException>()
              .having((e) => e.message, 'message', contains(message))),
          reason: failure);
      await Simulator.reset();
    }
  });

  // A non-square witness distinguishes a real transpose from identity.
  test('symbolic transpose rejects a false permutation identity', () async {
    final model = await leanModelOf(
        _Transpose(_Matrix([2, 3], ({name}) => _Entry(1, 1, name: name))),
        synthesizer: LeanSynthesizer(parameterization: _parameters));
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_transpose_identity :
    ($t (R := 2) (C := 3) (W := 1) (V := 1) 4#12).transposed = 4#12 := by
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
