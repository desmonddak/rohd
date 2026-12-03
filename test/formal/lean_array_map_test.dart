// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_array_map_test.dart
// Uniform symbolic element maps and independent raw replay.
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
  Logic get data => elements[0];
  Logic get tag => elements[1];

  _Entry(this.w, this.v, {String? name})
      : super([Logic(name: 'data', width: w), Logic(name: 'tag', width: v)],
            name: name ?? 'entry');

  @override
  _Entry clone({String? name}) => _Entry(w, v, name: name);
}

typedef _Matrix = TypedLogicArray<_Entry, LogicValue>;

class _Kernel extends Module {
  _Kernel(_Entry input, {bool invert = true, bool stateful = false})
      : super(definitionName: 'MapKernel_W${input.w}_V${input.v}_$invert') {
    input = addTypedInput('dataIn', input);
    final out = addTypedOutput('out', input.clone);
    out.data <=
        (stateful
            ? flop(Const(0), input.data)
            : invert
                ? ~input.data
                : input.data);
    out.tag <= input.tag;
  }
}

class _NestedKernel extends Module {
  late final Module child;
  final bool swapArguments;

  _NestedKernel(_Entry input,
      {int depth = 2,
      bool invert = true,
      bool stateful = false,
      this.swapArguments = false})
      : super(definitionName: 'NestedMapKernel_L$depth') {
    input = addTypedInput('dataIn', input);
    child = depth == 0
        ? _Kernel(input, invert: invert, stateful: stateful)
        : _NestedKernel(input,
            depth: depth - 1,
            invert: invert,
            stateful: stateful,
            swapArguments: swapArguments);
    addTypedOutput('out', input.clone) <= child.output('out');
  }
}

class _Harness extends Module {
  late final ArrayMap<_Entry> child;

  _Harness(_Matrix array, {bool hierarchical = false})
      : super(definitionName: 'MapHarness_H$hierarchical') {
    array = addTypedInput('array', array);
    child =
        ArrayMap<_Entry>(array, hierarchical ? _NestedKernel.new : _Kernel.new);
    addTypedOutput('mapped', array.clone) <= child.mapped;
  }
}

Map<Logic, LeanWidthExpr> _widths(_Matrix array) => {
      for (final entry in array.arrayElements) ...{
        entry.data: _w,
        entry.tag: _v
      }
    };

LeanParameterization? _parameters(Module module) {
  if (module is _Kernel || module is _NestedKernel) {
    final input = module.input('dataIn') as _Entry;
    final out = module.output('out') as _Entry;
    return LeanParameterization(values: {
      'W': input.w,
      'V': input.v
    }, widths: {
      input.data: _w,
      input.tag: _v,
      out.data: _w,
      out.tag: _v
    }, children: {
      if (module is _NestedKernel)
        module.child:
            module.swapArguments ? {'W': _v, 'V': _w} : {'W': _w, 'V': _v}
    });
  }
  if (module is! ArrayMap<_Entry> && module is! _Harness) {
    return null;
  }
  final array = module.input('array') as _Matrix;
  final out = module.output('mapped') as _Matrix;
  return LeanParameterization(values: {
    'R': array.dimensions[0],
    'C': array.dimensions[1],
    'W': array.arrayElements.first.w,
    'V': array.arrayElements.first.v
  }, widths: {
    ..._widths(array),
    ..._widths(out)
  }, arrayDimensions: {
    array: [_r, _c],
    out: [_r, _c]
  }, children: {
    if (module is ArrayMap<_Entry>)
      for (final kernel in module.elementModules) kernel: {'W': _w, 'V': _v},
    if (module is _Harness) module.child: {'R': _r, 'C': _c, 'W': _w, 'V': _v}
  });
}

LeanSynthesizer _synth({bool fourState = false}) => LeanSynthesizer(
    fourState: fourState, plainLocals: true, parameterization: _parameters);

String _binding(LeanModel model, {required bool fourState}) {
  final t = model.topName;
  final unfold = model.unfoldNames.join(', ');
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final ty = fourState ? 'LV' : 'BitVec';
  return '''
def elementTransform {W V : Nat} (bits : $ty (V + W)) : $ty (V + W) :=
  ${fourState ? 'LV.append (LV.extract W V bits) (LV.not (LV.extract 0 W bits))' : "(BitVec.extractLsb' W V bits) ++ ~~~(BitVec.extractLsb' 0 W bits)"}

theorem ${t}_map_region {R C W V : Nat} :
    $t.Valid R C W V ↔ 0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨hr, hc, hw, hv⟩
    have hp := Nat.mul_pos hr (Nat.mul_pos hc (show 0 < V + W by omega))
    have hp' := Nat.mul_pos (Nat.mul_pos hr hc) (show 0 < V + W by omega)
    simp only [$regions]
    omega

theorem ${t}_map_binding {R C W V : Nat}
    (array : $ty ((R * C) * (V + W))) :
    ($t (R := R) (C := C) (W := W) (V := V)
      ($ty.cast (by simp [Nat.mul_assoc]) array)).mapped =
      $ty.cast (by simp [Nat.mul_assoc])
        (Spec.mapFields${fourState ? 'Four' : ''} (R * C)
          (elementTransform (W := W) (V := V)) array) := by
  simp [$unfold, elementTransform${fourState ? ', Spec.mapFieldsFour, LV.cast, LV.extract, LV.append, LV.not' : ''}]
${fourState ? '' : '  rfl'}
#kernel_checked ${t}_map_region
#kernel_checked ${t}_map_binding

theorem ${t}_map_element {R C W V : Nat}
    (array : $ty ((R * C) * (V + W))) (i : Fin (R * C)) :
    ${fourState ? 'LV.extract' : "BitVec.extractLsb'"} (i.val * (V + W)) (V + W)
      (($t (R := R) (C := C) (W := W) (V := V)
        ($ty.cast (by simp [Nat.mul_assoc]) array)).mapped) =
      elementTransform (W := W) (V := V)
        (${fourState ? 'LV.extract' : "BitVec.extractLsb'"} (i.val * (V + W)) (V + W) array) := by
  rw [${t}_map_binding]
${fourState ? '''
  have h := Spec.mapFieldsFour_at (count := R * C) (w := V + W)
    (elementTransform (W := W) (V := V)) array i
  simpa only [LV.extract, LV.cast, BitVec.extractLsb'_cast] using h
''' : '''
  simpa only [Spec.unpackFields_at, BitVec.extractLsb'_cast] using
    Spec.mapFields_at (count := R * C) (w := V + W)
      (elementTransform (W := W) (V := V)) array i
'''}
#kernel_checked ${t}_map_element
#kernel_checked Spec.mapFields_typed
${fourState ? '' : '''
theorem ${t}_map_typed {R C W V : Nat}
    (array : BitVec ((R * C) * (V + W))) (i : Fin (R * C)) :
    (Spec.PackedLayout.pair (.bits W) (.bits V)).decode
      (BitVec.extractLsb' (i.val * (V + W)) (V + W)
        (($t (R := R) (C := C) (W := W) (V := V)
          (BitVec.cast (by simp [Nat.mul_assoc]) array)).mapped)) =
      (~~~(BitVec.extractLsb' (i.val * (V + W)) W array),
        BitVec.extractLsb' (i.val * (V + W) + W) V array) := by
  rw [${t}_map_element]
  simp only [elementTransform, Spec.PackedLayout.decode, Spec.PackedLayout.width,
    BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
  rw [Spec.extract_nested _ _ _ _ _ (by omega),
    Spec.extract_nested _ _ _ _ _ (by omega)]
  simp
  rfl
#kernel_checked ${t}_map_typed
'''}
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Identical outer wrappers are insufficient evidence of uniformity: the
  // checked definition closure includes all nested operations and arguments.
  test('hierarchical array maps bind complete stateless kernel closures',
      () async {
    final checks = LeanChecks();
    for (final fourState in [false, true]) {
      for (final nested in [false, true]) {
        final array = _Matrix([2, 3], ({name}) => _Entry(8, 3, name: name));
        final model = await leanModelOf(
            nested
                ? _Harness(array, hierarchical: true)
                : ArrayMap<_Entry>(array, _NestedKernel.new),
            synthesizer: _synth(fourState: fourState));
        checks.add(model, _binding(model, fourState: fourState),
            imports: const ['Rohd.Spec.ArrayMap']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // A changed leaf is hidden behind several modules with identical outer
  // definition names and port geometry. Closure comparison must still reject
  // it; so must a deeply nested register or a seed-equal argument swap.
  test('hierarchical array maps reject hidden leaf state and argument changes',
      () async {
    for (final failure in ['different', 'stateful', 'arguments']) {
      var index = 0;
      final dut = ArrayMap<_Entry>(
          _Matrix([2, 2], ({name}) => _Entry(8, 8, name: name)), (entry) {
        final first = index++ == 0;
        return _NestedKernel(entry,
            invert: failure != 'different' || first,
            stateful: failure == 'stateful' && !first,
            swapArguments: failure == 'arguments' && !first);
      });
      await expectLater(
          leanModelOf(dut, synthesizer: _synth()),
          throwsA(isA<LeanSynthesisException>().having(
              (e) => e.message,
              'message',
              contains(switch (failure) {
                'stateful' => 'stateless',
                'arguments' => 'Incompatible dependent-width',
                _ => 'identical'
              }))),
          reason: failure);
      await Simulator.reset();
    }
  });

  // The actual kernel and its complete parameter binding must be identical at
  // every position. Counts and field widths remain independent in each proof.
  test('uniform array maps bind arbitrary counts and dual-rail element laws',
      () async {
    final checks = LeanChecks();
    for (final fourState in [false, true]) {
      for (final nested in [false, true]) {
        final array = _Matrix([2, 3], ({name}) => _Entry(8, 3, name: name));
        final model = await leanModelOf(
            nested ? _Harness(array) : ArrayMap<_Entry>(array, _Kernel.new),
            synthesizer: _synth(fourState: fourState));
        checks.add(model, _binding(model, fourState: fourState),
            imports: const ['Rohd.Spec.ArrayMap']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Z in the transformed field becomes X under NOT; Z in the transported
  // field must survive. Distinct lane patterns expose rewiring mistakes.
  test('uniform array maps replay raw transformed and transported fields',
      () async {
    final checks = LeanChecks();
    for (final (nested, hierarchical) in [
      (false, false),
      (true, false),
      (false, true),
      (true, true)
    ]) {
      for (final (rows, cols, w, v) in [
        (1, 1, 1, 2),
        (2, 3, 8, 3),
        (3, 2, 65, 7)
      ]) {
        final array =
            _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name));
        final dut = nested
            ? _Harness(array, hierarchical: hierarchical)
            : ArrayMap<_Entry>(
                array, hierarchical ? _NestedKernel.new : _Kernel.new);
        final model =
            await leanModelOf(dut, synthesizer: _synth(fourState: true));
        final events = <Map<String, LogicValue>>[];
        final expected = <Map<String, LogicValue>>[];
        final states = [
          LogicValue.zero,
          LogicValue.one,
          LogicValue.x,
          LogicValue.z
        ];
        for (var seed = 0; seed < 4; seed++) {
          final fields = <LogicValue>[];
          final mapped = <LogicValue>[];
          for (var i = 0; i < rows * cols; i++) {
            final data = LogicValue.filled(w, states[(seed + i) % 4]);
            final tag = LogicValue.filled(v, states[(seed + i + 1) % 4]);
            fields.addAll([data, tag]);
            mapped.addAll([~data, tag]);
          }
          events.add({'array': fields.rconcat()});
          expected.add({'mapped': mapped.rconcat()});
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

  // Equal seed widths are not a license to permute symbolic parameters.
  // Stateful or position-dependent kernels cannot receive an all-count map.
  test('uniform array maps reject heterogeneous stateful and rebound kernels',
      () async {
    for (final failure in ['different', 'stateful', 'arguments']) {
      var index = 0;
      final dut = ArrayMap<_Entry>(
          _Matrix([2, 2], ({name}) => _Entry(8, 8, name: name)),
          (entry) => _Kernel(entry,
              invert: failure != 'different' || index++ == 0,
              stateful: failure == 'stateful'));
      LeanParameterization? parameters(Module module) {
        final base = _parameters(module);
        if (!identical(module, dut) || failure != 'arguments') {
          return base;
        }
        return LeanParameterization(
            values: base!.values,
            widths: base.widths,
            arrayDimensions: base.arrayDimensions,
            children: {
              for (final (i, kernel) in dut.elementModules.indexed)
                kernel: i == 0 ? {'W': _w, 'V': _v} : {'W': _v, 'V': _w}
            });
      }

      await expectLater(
          leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  plainLocals: true, parameterization: parameters)),
          throwsA(isA<LeanSynthesisException>().having(
              (e) => e.message,
              'message',
              contains(failure == 'stateful' ? 'stateless' : 'identical'))));
      await Simulator.reset();
    }
  });

  // Four-state NOT changes Z into X in the transformed field, while the tag
  // is transported unchanged. The actual generated map cannot be identity.
  test('uniform array maps reject a false four-state identity', () async {
    final model = await leanModelOf(
        ArrayMap<_Entry>(
            _Matrix([1, 1], ({name}) => _Entry(1, 1, name: name)), _Kernel.new),
        synthesizer: _synth(fourState: true));
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_map_identity :
    ($t (R := 1) (C := 1) (W := 1) (V := 1) (⟨3#2, 3#2⟩ : LV 2)).mapped =
      (⟨3#2, 3#2⟩ : LV 2) := by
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
