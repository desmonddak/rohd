// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_array_algebra_test.dart
// Compositional equivalence of real mapped/transposed array hardware.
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
const _kr = LeanWidthExpr.parameter('KR');
const _kc = LeanWidthExpr.parameter('KC');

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
  final List<_Kernel> kernels = [];

  _Kernel(_Entry input, {bool fused = false, bool constantData = false})
      : super(
            definitionName: 'AlgebraKernel_W${input.w}_V${input.v}'
                '_F${fused}_Constant$constantData') {
    input = addTypedInput('dataIn', input);
    final out = addTypedOutput('out', input.clone);
    if (fused) {
      final first = _Kernel(input);
      final second = _Kernel(first.output('out') as _Entry);
      kernels.addAll([first, second]);
      out <= second.output('out');
    } else {
      out.data <= (constantData ? Const(1, width: input.w) : ~input.data);
      out.tag <= input.tag;
    }
  }
}

class _Composition extends Module {
  late final ArrayMap<_Entry> first;
  late final ArrayMap<_Entry> second;
  late final ArrayMap<_Entry> fused;
  late final ArrayMap<_Entry> afterTranspose;

  _Composition(_Matrix array) : super(definitionName: 'ArrayComposition') {
    array = addTypedInput('array', array);
    first = ArrayMap<_Entry>(array, _Kernel.new);
    second = ArrayMap<_Entry>(first.mapped, _Kernel.new);
    fused = ArrayMap<_Entry>(array, (entry) => _Kernel(entry, fused: true));
    addTypedOutput('serial', array.clone) <= second.mapped;
    addTypedOutput('fused', array.clone) <= fused.mapped;
    final view = array.transpose();
    final transposed = addTypedOutput('transposed', view.clone);
    transposed <= view;
    afterTranspose = ArrayMap<_Entry>(transposed, _Kernel.new);
    addTypedOutput('transposeMap', view.clone) <= afterTranspose.mapped;
    addTypedOutput('mapTranspose', view.clone) <= first.mapped.transpose();
  }
}

class _Harness extends Module {
  late final _Composition child;

  _Harness(_Matrix array) : super(definitionName: 'ArrayCompositionHarness') {
    array = addTypedInput('array', array);
    child = _Composition(array);
    for (final entry in child.outputs.entries) {
      final port = entry.value as _Matrix;
      addTypedOutput(entry.key, port.clone) <= port;
    }
  }
}

class _IndexedComposition extends Module {
  late final ArrayMap<_Entry> map;
  late final _Kernel afterSelect;

  _IndexedComposition(_Matrix array, Logic row, Logic column,
      {bool constantData = false})
      : super(
            definitionName: 'IndexedComposition_D${array.dimensions.join("_")}'
                '_W${array.elementWidth}_R${row.width}_C${column.width}'
                '_Constant$constantData') {
    array = addTypedInput('array', array);
    row = addInput('row', row, width: row.width);
    column = addInput('column', column, width: column.width);
    final selected = ArrayIndex<_Entry>.matrix(array, row, column).selected;
    addTypedOutput('source', selected.clone) <= selected;
    map = ArrayMap<_Entry>(
        array, (entry) => _Kernel(entry, constantData: constantData));
    addTypedOutput('mapSelect', selected.clone) <=
        ArrayIndex<_Entry>.matrix(map.mapped, row, column).selected;
    afterSelect = _Kernel(selected, constantData: constantData);
    addTypedOutput('selectMap', selected.clone) <= afterSelect.output('out');
    final view = array.transpose();
    final transposed = addTypedOutput('transposed', view.clone);
    transposed <= view;
    addTypedOutput('transposeSelect', selected.clone) <=
        ArrayIndex<_Entry>.matrix(transposed, column, row).selected;
  }
}

class _IndexHarness extends Module {
  late final _IndexedComposition child;

  _IndexHarness(_Matrix array, Logic row, Logic column,
      {bool constantData = false})
      : super(definitionName: 'IndexedCompositionHarness') {
    array = addTypedInput('array', array);
    row = addInput('row', row, width: row.width);
    column = addInput('column', column, width: column.width);
    child = _IndexedComposition(array, row, column, constantData: constantData);
    for (final entry in child.outputs.entries) {
      final port = entry.value;
      addTypedOutput(entry.key, port.cloneTyped) <= port;
    }
  }
}

Map<Logic, LeanWidthExpr> _widths(TypedLogicArray<_Entry, Object?> array) => {
      for (final entry in array.arrayElements) ...{
        entry.data: _w,
        entry.tag: _v
      }
    };

LeanParameterization? _parameters(Module module) {
  if (module is ArrayIndex<_Entry>) {
    final array = module.input('array') as _Matrix;
    final entry = array.arrayElements.first;
    return LeanParameterization(values: {
      'R': array.dimensions[0],
      'C': array.dimensions[1],
      'W': entry.w,
      'V': entry.v,
      'KR': module.input('row').width,
      'KC': module.input('column').width
    }, widths: {
      ..._widths(array),
      module.selected.data: _w,
      module.selected.tag: _v,
      module.input('row'): _kr,
      module.input('column'): _kc
    }, arrayDimensions: {
      array: [_r, _c]
    });
  }
  if (module is _IndexedComposition || module is _IndexHarness) {
    return _indexedParameters(module);
  }
  if (module is _Kernel) {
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
      for (final child in module.kernels) child: {'W': _w, 'V': _v}
    });
  }
  if (module is! ArrayMap<_Entry> &&
      module is! _Composition &&
      module is! _Harness) {
    return null;
  }
  final array = module.input('array') as _Matrix;
  final arrays = [
    array,
    ...module.outputs.values.cast<_Matrix>(),
    if (module is _Composition) module.first.mapped
  ];
  return LeanParameterization(values: {
    'R': array.dimensions[0],
    'C': array.dimensions[1],
    'W': array.arrayElements.first.w,
    'V': array.arrayElements.first.v
  }, widths: {
    for (final port in arrays) ..._widths(port)
  }, arrayDimensions: {
    for (final port in arrays)
      port: const ['transposed', 'transposeMap', 'mapTranspose']
              .contains(port.name)
          ? [_c, _r]
          : [_r, _c]
  }, arrayTransposes: {
    if (module is _Composition) ...{
      module.output('transposed') as _Matrix: array,
      module.output('mapTranspose') as _Matrix: module.first.mapped
    }
  }, children: {
    if (module is ArrayMap<_Entry>)
      for (final kernel in module.elementModules) kernel: {'W': _w, 'V': _v},
    if (module is _Composition) ...{
      for (final child in [module.first, module.second, module.fused])
        child: {'R': _r, 'C': _c, 'W': _w, 'V': _v},
      module.afterTranspose: {'R': _c, 'C': _r, 'W': _w, 'V': _v}
    },
    if (module is _Harness) module.child: {'R': _r, 'C': _c, 'W': _w, 'V': _v}
  });
}

LeanParameterization _indexedParameters(Module module) {
  final array = module.input('array') as _Matrix;
  final entry = array.arrayElements.first;
  final arrays = [array, ...module.outputs.values.whereType<_Matrix>()];
  return LeanParameterization(values: {
    'R': array.dimensions[0],
    'C': array.dimensions[1],
    'W': entry.w,
    'V': entry.v,
    'KR': module.input('row').width,
    'KC': module.input('column').width
  }, widths: {
    for (final port in arrays) ..._widths(port),
    for (final port in module.outputs.values.whereType<_Entry>()) ...{
      port.data: _w,
      port.tag: _v
    },
    module.input('row'): _kr,
    module.input('column'): _kc
  }, arrayDimensions: {
    array: [_r, _c],
    module.output('transposed') as _Matrix: [_c, _r]
  }, arrayTransposes: {
    if (module is _IndexedComposition)
      module.output('transposed') as _Matrix: array
  }, children: {
    if (module is _IndexedComposition) ...{
      module.map: {'R': _r, 'C': _c, 'W': _w, 'V': _v},
      module.afterSelect: {'W': _w, 'V': _v}
    },
    if (module is _IndexHarness)
      module.child: {'R': _r, 'C': _c, 'W': _w, 'V': _v, 'KR': _kr, 'KC': _kc}
  });
}

String _indexedBinding(LeanModel model,
    {required bool fourState, required bool constantData}) {
  final t = model.topName;
  final call = '$t (R := R) (C := C) (W := W) (V := V)';
  final ty = fourState ? 'LV' : 'BitVec';
  final index = 'Spec.matrixIndex${fourState ? 'Four' : ''}';
  final map = 'Spec.matrixMap${fourState ? 'Four' : ''}';
  final transpose = 'Spec.transposeFields${fourState ? 'Four' : ''}';
  final transformedData = constantData
      ? fourState
          ? 'LV.ofBV 1#W'
          : '1#W'
      : fourState
          ? 'LV.not (LV.extract 0 W bits)'
          : "~~~(BitVec.extractLsb' 0 W bits)";
  const f = 'indexTransform (W := W) (V := V)';
  final unfold = model.unfoldNames.join(', ');
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  return '''
def indexTransform {W V : Nat} (bits : $ty (V + W)) : $ty (V + W) :=
  ${fourState ? 'LV.append (LV.extract W V bits) ($transformedData)' : "(BitVec.extractLsb' W V bits) ++ ($transformedData)"}

theorem ${t}_index_region {R C W V KR KC : Nat} :
    $t.Valid R C W V KR KC ↔
      0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V ∧ 0 < KR ∧ 0 < KC ∧
        R ≤ 2 ^ KR ∧ C ≤ 2 ^ KC := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨hr, hc, hw, hv, hkr, hkc, hrows, hcols⟩
    have hs : 0 < V + W := by omega
    have hrc := Nat.mul_pos hr (Nat.mul_pos hc hs)
    have hcr := Nat.mul_pos hc (Nat.mul_pos hr hs)
    have hflat := Nat.mul_pos (Nat.mul_pos hr hc) hs
    simp only [$regions]
    omega

theorem ${t}_index_routes {R C W V KR KC : Nat}
    (array : $ty (R * (C * (V + W)))) (row : $ty KR) (column : $ty KC) :
    ($call array row column).source = $index R C array row column ∧
    ($call array row column).mapSelect =
      $index R C ($map R C ($f) array) row column ∧
    ($call array row column).selectMap =
      ($f) ($index R C array row column) ∧
    ($call array row column).transposeSelect =
      $index C R ($transpose R C array) column row := by
  simp [$unfold, $map, indexTransform${fourState ? ', LV.cast, LV.extract, LV.append, LV.not, LV.ofBV, Spec.mapFieldsFour' : ', Spec.mapFields'}]

theorem ${t}_index_map_region {R C W V KR KC : Nat}
    (array : $ty (R * (C * (V + W)))) (row : $ty KR) (column : $ty KC) :
    (($call array row column).mapSelect = ($call array row column).selectMap) ↔
      (${fourState ? 'row.known = true ∧ column.known = true ∧ row.val.toNat < R ∧ column.val.toNat < C' : 'row.toNat < R ∧ column.toNat < C'}) ∨
        ($f) (${fourState ? 'LV.allX (V + W)' : '0#(V + W)'}) =
          ${fourState ? 'LV.allX (V + W)' : '0#(V + W)'} := by
  rcases ${t}_index_routes array row column with ⟨_, hm, hs, _⟩
  rw [hm, hs]
  exact ${index}_map_iff _ _ _ _

theorem ${t}_index_transpose {R C W V KR KC : Nat}
    (array : $ty (R * (C * (V + W)))) (row : $ty KR) (column : $ty KC) :
    ($call array row column).transposeSelect = ($call array row column).source := by
  rcases ${t}_index_routes array row column with ⟨hs, _, _, ht⟩
  rw [hs, ht]
  exact ${index}_transpose _ _ _
#kernel_checked ${t}_index_region
#kernel_checked ${t}_index_routes
#kernel_checked ${t}_index_map_region
#kernel_checked ${t}_index_transpose
#kernel_checked ${index}_map_selected
${fourState && !constantData ? '''
theorem ${t}_index_map_preserves_exception {R C W V KR KC : Nat}
    (array : LV (R * (C * (V + W)))) (row : LV KR) (column : LV KC) :
    ($call array row column).mapSelect = ($call array row column).selectMap := by
  apply (${t}_index_map_region array row column).2
  right
  have ones : BitVec.extractLsb' 0 W (BitVec.allOnes (V + W)) = BitVec.allOnes W := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have total : i < V + W := by omega
    simp [hi, total]
  apply LV.ext <;> simp [indexTransform, LV.allX, LV.extract, LV.append, LV.not, ones]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i < W
  · simp [BitVec.getLsbD_append, BitVec.getElem_append, hi, low]
  · have upper : i - W < V := by omega
    have total : W + (i - W) < V + W := by omega
    simp [BitVec.getLsbD_append, BitVec.getElem_append, hi, low, upper, total]
#kernel_checked ${t}_index_map_preserves_exception
''' : ''}
''';
}

String _binding(LeanModel model, {required bool fourState}) {
  final t = model.topName;
  final call = '$t (R := R) (C := C) (W := W) (V := V)';
  final ty = fourState ? 'LV' : 'BitVec';
  final matrixMap = 'Spec.matrixMap${fourState ? 'Four' : ''}';
  final transpose = 'Spec.transposeFields${fourState ? 'Four' : ''}';
  final unfold = model.unfoldNames.join(', ');
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  return '''
def transform {W V : Nat} (bits : $ty (V + W)) : $ty (V + W) :=
  ${fourState ? 'LV.append (LV.extract W V bits) (LV.not (LV.extract 0 W bits))' : "(BitVec.extractLsb' W V bits) ++ ~~~(BitVec.extractLsb' 0 W bits)"}

theorem ${t}_composition_region {R C W V : Nat} :
    $t.Valid R C W V ↔ 0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨hr, hc, hw, hv⟩
    have hs : 0 < V + W := by omega
    have hrc := Nat.mul_pos hr (Nat.mul_pos hc hs)
    have hcr := Nat.mul_pos hc (Nat.mul_pos hr hs)
    have hrc' := Nat.mul_pos (Nat.mul_pos hr hc) hs
    have hcr' := Nat.mul_pos (Nat.mul_pos hc hr) hs
    simp only [$regions]
    omega

theorem ${t}_composition_routes {R C W V : Nat}
    (array : $ty (R * (C * (V + W)))) :
    let f := transform (W := W) (V := V)
    ($call array).serial = $matrixMap R C f ($matrixMap R C f array) ∧
    ($call array).fused = $matrixMap R C (fun e => f (f e)) array ∧
    ($call array).mapTranspose = $transpose R C ($matrixMap R C f array) ∧
    ($call array).transposeMap = $matrixMap C R f ($transpose R C array) := by
  simp [$unfold, $matrixMap, transform${fourState ? ', LV.cast, LV.extract, LV.append, LV.not, Spec.mapFieldsFour' : ', Spec.mapFields'}]
#kernel_checked ${t}_composition_region
#kernel_checked ${t}_composition_routes

theorem ${t}_fusion {R C W V : Nat} (array : $ty (R * (C * (V + W)))) :
    ($call array).serial = ($call array).fused := by
  rcases ${t}_composition_routes array with ⟨hs, hf, _, _⟩
  rw [hs, hf]
  exact ${matrixMap}_fusion _ _ array

theorem ${t}_commutation {R C W V : Nat} (array : $ty (R * (C * (V + W)))) :
    ($call array).mapTranspose = ($call array).transposeMap := by
  rcases ${t}_composition_routes array with ⟨_, _, hmt, htm⟩
  rw [hmt, htm]
  exact ${matrixMap}_transpose _ array
#kernel_checked ${t}_fusion
#kernel_checked ${t}_commutation
#kernel_checked Spec.mapFields${fourState ? 'Four' : ''}_fusion
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Both X-preserving inversion and a non-X-preserving constant kernel have
  // guarded selection laws. Only the former permits invalid-address rewrites.
  test('indexed array algebra binds exact map and transpose selection regions',
      () async {
    final checks = LeanChecks();
    for (final fourState in [false, true]) {
      for (final nested in [false, true]) {
        for (final constantData in [false, true]) {
          final array = _Matrix([2, 3], ({name}) => _Entry(8, 3, name: name));
          final dut = nested
              ? _IndexHarness(array, Logic(width: 2), Logic(width: 3),
                  constantData: constantData)
              : _IndexedComposition(array, Logic(width: 2), Logic(width: 3),
                  constantData: constantData);
          final model = await leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  fourState: fourState,
                  invalidConstantsAsZero: !fourState,
                  plainLocals: true,
                  parameterization: _parameters));
          checks.add(
              model,
              _indexedBinding(model,
                  fourState: fourState, constantData: constantData),
              imports: const ['Rohd.Spec.ArrayAlgebra']);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // Independent expected fields distinguish invalid selection from a mapped
  // invalid result, while swapped unequal-width axes exercise transpose.
  test('indexed array algebra replays legal and exceptional raw coordinates',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      for (final constantData in [false, true]) {
        for (final (rows, cols, w, v, kr, kc) in [
          (1, 1, 1, 2, 1, 2),
          (2, 3, 8, 3, 2, 3),
          (3, 2, 65, 7, 65, 66)
        ]) {
          final array =
              _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name));
          final dut = nested
              ? _IndexHarness(array, Logic(width: kr), Logic(width: kc),
                  constantData: constantData)
              : _IndexedComposition(array, Logic(width: kr), Logic(width: kc),
                  constantData: constantData);
          final model = await leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  fourState: true,
                  plainLocals: true,
                  parameterization: _parameters));
          final addresses = [
            for (var r = 0; r < rows; r++)
              for (var c = 0; c < cols; c++)
                (LogicValue.ofInt(r, kr), LogicValue.ofInt(c, kc)),
            (LogicValue.ofInt(rows, kr), LogicValue.ofInt(0, kc)),
            (LogicValue.ofInt(0, kr), LogicValue.ofInt(cols, kc)),
            (LogicValue.filled(kr, LogicValue.x), LogicValue.ofInt(0, kc)),
            (LogicValue.filled(kr, LogicValue.z), LogicValue.ofInt(0, kc)),
            (LogicValue.ofInt(0, kr), LogicValue.filled(kc, LogicValue.x)),
            (LogicValue.ofInt(0, kr), LogicValue.filled(kc, LogicValue.z)),
            if (kr > 32)
              (
                LogicValue.ofBigInt(BigInt.one << (kr - 1), kr),
                LogicValue.ofInt(0, kc)
              ),
            if (kc > 32)
              (
                LogicValue.ofInt(0, kr),
                LogicValue.ofBigInt(BigInt.one << (kc - 1), kc)
              )
          ];
          final events = <Map<String, LogicValue>>[];
          final expected = <Map<String, LogicValue>>[];
          final states = [
            LogicValue.zero,
            LogicValue.one,
            LogicValue.x,
            LogicValue.z
          ];
          final invalidData = LogicValue.filled(w, LogicValue.x);
          final invalidTag = LogicValue.filled(v, LogicValue.x);
          final invalidElement = LogicValue.filled(w + v, LogicValue.x);
          LogicValue transform(LogicValue data) =>
              constantData ? LogicValue.ofInt(1, w) : ~data;
          for (var seed = 0; seed < 5; seed++) {
            final data = [
              for (var i = 0; i < rows * cols; i++)
                if (seed == 4)
                  LogicValue.ofBigInt(BigInt.from(i + 1), w)
                else
                  LogicValue.filled(w, states[(seed + i) % 4])
            ];
            final tags = [
              for (var i = 0; i < rows * cols; i++)
                if (seed == 4)
                  LogicValue.ofBigInt(BigInt.from(i + 2), v)
                else
                  LogicValue.filled(v, states[(seed + i + 1) % 4])
            ];
            final values = [
              for (var i = 0; i < rows * cols; i++) [data[i], tags[i]].rconcat()
            ];
            final transposed = [
              for (var c = 0; c < cols; c++)
                for (var r = 0; r < rows; r++) values[r * cols + c]
            ].rconcat();
            for (final (row, column) in addresses) {
              final legal = row.isValid &&
                  column.isValid &&
                  row.toBigInt() < BigInt.from(rows) &&
                  column.toBigInt() < BigInt.from(cols);
              final index = legal ? row.toInt() * cols + column.toInt() : null;
              final selectedData = index == null ? invalidData : data[index];
              final selectedTag = index == null ? invalidTag : tags[index];
              final source = [selectedData, selectedTag].rconcat();
              final mapped = [transform(selectedData), selectedTag].rconcat();
              events.add(
                  {'array': values.rconcat(), 'row': row, 'column': column});
              expected.add({
                'source': source,
                'mapSelect': legal ? mapped : invalidElement,
                'selectMap': mapped,
                'transposed': transposed,
                'transposeSelect': source
              });
            }
          }
          final rtl = systemVerilogFourState(dut, events);
          if (rtl == null) {
            markTestSkipped('Icarus Verilog (iverilog) not found.');
            return;
          }
          expect(rtl, expected,
              reason: 'nested=$nested constant=$constantData $rows/$cols/$w');
          expect(await rohdEventTrace(dut, events), expected);
          for (final (i, input) in events.indexed) {
            model.addVector(input, rtl[i]);
          }
          checks.add(model, model.vectorGuards());
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // Replacing an array-wide constant map by a post-selection kernel changes
  // the invalid result: all X (or abstract zero) acquires known-one data.
  test('indexed array algebra rejects unguarded constant-map interchange',
      () async {
    for (final fourState in [false, true]) {
      final model = await leanModelOf(
          _IndexedComposition(
              _Matrix([1, 1], ({name}) => _Entry(1, 1, name: name)),
              Logic(),
              Logic(),
              constantData: true),
          synthesizer: LeanSynthesizer(
              fourState: fourState,
              invalidConstantsAsZero: !fourState,
              plainLocals: true,
              parameterization: _parameters));
      final call = '${model.topName} (R := 1) (C := 1) (W := 1) (V := 1)';
      final args =
          fourState ? '(LV.ofBV 0#2) (LV.allX 1) (LV.ofBV 0#1)' : '0#2 1#1 0#1';
      final result = await (LeanChecks()..add(model, '''
theorem false_constant_map_interchange :
    ($call $args).mapSelect = ($call $args).selectMap := by
  decide
''')).build();
      expect(result, isNotNull);
      expect(result!.exitCode, isNot(0));
      expect(result.output, contains('decide'));
      expect(result.output, isNot(contains('failed to synthesize')));
      expect(result.output, isNot(contains('Unknown identifier')));
      expect(result.output, isNot(contains('type mismatch')));
      await Simulator.reset();
    }
  });

  // Kernel composition and axis reordering have different real hierarchies,
  // but their parameter spaces and arbitrary payload semantics must coincide.
  test('array algebra binds fusion and transpose commutation to hardware',
      () async {
    final checks = LeanChecks();
    for (final fourState in [false, true]) {
      for (final nested in [false, true]) {
        final array = _Matrix([2, 3], ({name}) => _Entry(8, 3, name: name));
        final model = await leanModelOf(
            nested ? _Harness(array) : _Composition(array),
            synthesizer: LeanSynthesizer(
                fourState: fourState,
                plainLocals: true,
                parameterization: _parameters));
        checks.add(model, _binding(model, fourState: fourState),
            imports: const ['Rohd.Spec.ArrayAlgebra']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Z in the data field becomes X after two NOTs; Z in a transported tag
  // survives. Distinct known elements additionally expose wrong permutations.
  test('array algebra replays maps and transposes without dropping rails',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      for (final (rows, cols, w, v) in [
        (1, 1, 1, 2),
        (2, 3, 8, 3),
        (3, 2, 65, 7)
      ]) {
        final array =
            _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name));
        final dut = nested ? _Harness(array) : _Composition(array);
        final model = await leanModelOf(dut,
            synthesizer: LeanSynthesizer(
                fourState: true,
                plainLocals: true,
                parameterization: _parameters));
        final events = <Map<String, LogicValue>>[];
        final expected = <Map<String, LogicValue>>[];
        final states = [
          LogicValue.zero,
          LogicValue.one,
          LogicValue.x,
          LogicValue.z
        ];
        LogicValue transpose(List<LogicValue> values) => [
              for (var c = 0; c < cols; c++)
                for (var r = 0; r < rows; r++) values[r * cols + c]
            ].rconcat();
        for (var seed = 0; seed < 5; seed++) {
          final values = <LogicValue>[];
          final once = <LogicValue>[];
          final twice = <LogicValue>[];
          for (var i = 0; i < rows * cols; i++) {
            final data = seed == 4
                ? LogicValue.ofBigInt(BigInt.from(i + 1), w)
                : LogicValue.filled(w, states[(seed + i) % 4]);
            final tag = seed == 4
                ? LogicValue.ofBigInt(BigInt.from(i + 2), v)
                : LogicValue.filled(v, states[(seed + i + 1) % 4]);
            values.add([data, tag].rconcat());
            once.add([~data, tag].rconcat());
            twice.add([~~data, tag].rconcat());
          }
          events.add({'array': values.rconcat()});
          expected.add({
            'serial': twice.rconcat(),
            'fused': twice.rconcat(),
            'transposed': transpose(values),
            'mapTranspose': transpose(once),
            'transposeMap': transpose(once)
          });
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

  // Fusion preserves semantics, but it does not license a two-state
  // double-NOT cancellation when a mapped data bit is Z.
  test('array algebra rejects a false four-state double-NOT cancellation',
      () async {
    final model = await leanModelOf(
        _Composition(_Matrix([1, 1], ({name}) => _Entry(1, 1, name: name))),
        synthesizer: LeanSynthesizer(
            fourState: true, plainLocals: true, parameterization: _parameters));
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_double_not_identity :
    ($t (R := 1) (C := 1) (W := 1) (V := 1) (⟨3#2, 3#2⟩ : LV 2)).fused =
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
