// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_layouts_test.dart
// Symbolic typed layout codecs and generated typed-array primitive bindings.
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
const _r = LeanWidthExpr.parameter('R');
const _c = LeanWidthExpr.parameter('C');
const _i = LeanWidthExpr.parameter('I');
const _j = LeanWidthExpr.parameter('J');
const _k = LeanWidthExpr.parameter('K');
const _kr = LeanWidthExpr.parameter('KR');
const _kc = LeanWidthExpr.parameter('KC');

class _Entry extends LogicStructure {
  final int dataWidth;
  final int tagWidth;
  Logic get data => elements[0];
  Logic get tag => elements[1];

  _Entry(this.dataWidth, this.tagWidth, {String? name})
      : super([
          Logic(name: 'data', width: dataWidth),
          Logic(name: 'tag', width: tagWidth)
        ], name: name ?? 'entry');

  @override
  _Entry clone({String? name}) => _Entry(dataWidth, tagWidth, name: name);
}

typedef _Matrix = TypedLogicArray<_Entry, LogicValue>;

Map<Logic, LeanWidthExpr> _widths(_Matrix matrix) => {
      for (final entry in matrix.arrayElements) ...{
        entry.data: _w,
        entry.tag: _v
      }
    };

class _LayoutRegister extends Module {
  final int rows;
  final int cols;
  late final FlipFlop<_Matrix> register;
  _Matrix get q => output('q') as _Matrix;

  _LayoutRegister(this.rows, this.cols, int w, int v,
      {Logic? clock,
      Logic? reset,
      Logic? enable,
      Logic? select,
      _Matrix? a,
      _Matrix? b})
      : super(definitionName: 'LayoutRegister_R${rows}_C$cols') {
    final clk = addInput('clk', clock ?? Logic());
    reset = addInput('reset', reset ?? Logic());
    enable = addInput('enable', enable ?? Logic());
    select = addInput('select', select ?? Logic());
    _Matrix matrix(String name) => TypedLogicArray<_Entry, LogicValue>(
        [rows, cols], ({name}) => _Entry(w, v, name: name),
        name: name);
    a = addTypedInput('a', a ?? matrix('a'));
    b = addTypedInput('b', b ?? matrix('b'));
    final selected = addTypedOutput('selected', a.clone);
    selected <= mux<_Matrix>(select, a, b);
    register = FlipFlop<_Matrix>(clk, selected, en: enable, reset: reset);
    addTypedOutput('q', a.clone) <= register.q;
  }

  LeanParameterization parameters() {
    final a = input('a') as _Matrix;
    return LeanParameterization(values: {
      'W': a.arrayElements.first.dataWidth,
      'V': a.arrayElements.first.tagWidth
    }, widths: {
      ..._widths(a),
      ..._widths(input('b') as _Matrix),
      ..._widths(output('selected') as _Matrix),
      ..._widths(q)
    }, children: {
      register: {'W': _w, 'V': _v}
    });
  }
}

class _LayoutHarness extends Module {
  late final _LayoutRegister child;

  _LayoutHarness(int rows, int cols, int w, int v, Logic clock)
      : super(definitionName: 'LayoutHarness_R${rows}_C$cols') {
    final clk = addInput('clk', clock);
    final reset = addInput('reset', Logic());
    final enable = addInput('enable', Logic());
    final select = addInput('select', Logic());
    _Matrix matrix() => TypedLogicArray<_Entry, LogicValue>(
        [rows, cols], ({name}) => _Entry(w, v, name: name));
    final a = addTypedInput('a', matrix());
    final b = addTypedInput('b', matrix());
    child = _LayoutRegister(rows, cols, w, v,
        clock: clk, reset: reset, enable: enable, select: select, a: a, b: b);
    addTypedOutput('selected', a.clone) <= child.output('selected');
    addTypedOutput('q', a.clone) <= child.q;
  }

  LeanParameterization parameters() {
    final a = input('a') as _Matrix;
    return LeanParameterization(values: {
      'W': a.arrayElements.first.dataWidth,
      'V': a.arrayElements.first.tagWidth
    }, widths: {
      ..._widths(a),
      ..._widths(input('b') as _Matrix),
      ..._widths(output('selected') as _Matrix),
      ..._widths(output('q') as _Matrix)
    }, children: {
      child: {'W': _w, 'V': _v}
    });
  }
}

LeanParameterization? _parameters(Module module) {
  if (module is _LayoutHarness) {
    return module.parameters();
  }
  if (module is _LayoutRegister) {
    return module.parameters();
  }
  if (module is FlipFlop<_Matrix>) {
    final d = module.input('d') as _Matrix;
    return LeanParameterization(values: {
      'W': d.arrayElements.first.dataWidth,
      'V': d.arrayElements.first.tagWidth
    }, widths: {
      ..._widths(d),
      ..._widths(module.q)
    });
  }
  return null;
}

LeanParameterization? _symbolicParameters(Module module) {
  if (module is! _LayoutHarness &&
      module is! _LayoutRegister &&
      module is! FlipFlop<_Matrix>) {
    return null;
  }
  final arrays = [...module.inputs.values, ...module.outputs.values]
      .whereType<_Matrix>()
      .toList();
  final first = arrays.first;
  final children = <Module>[
    if (module is _LayoutHarness) module.child,
    if (module is _LayoutRegister) module.register
  ];
  return LeanParameterization(values: {
    'R': first.dimensions[0],
    'C': first.dimensions[1],
    'W': first.arrayElements.first.dataWidth,
    'V': first.arrayElements.first.tagWidth
  }, widths: {
    for (final array in arrays) ..._widths(array)
  }, arrayDimensions: {
    for (final array in arrays) array: [_r, _c]
  }, children: {
    for (final child in children) child: {'R': _r, 'C': _c, 'W': _w, 'V': _v}
  });
}

const _layoutProofs = '''
def matrixLayout (R C W V : Nat) : Spec.PackedLayout :=
  .array R (.array C (.pair (.bits W) (.bits V)))

theorem matrix_codec (R C W V : Nat) (value : (matrixLayout R C W V).Value)
    (packed : BitVec (matrixLayout R C W V).width) :
    (matrixLayout R C W V).decode ((matrixLayout R C W V).encode value) = value ∧
      (matrixLayout R C W V).encode ((matrixLayout R C W V).decode packed) = packed :=
  ⟨Spec.PackedLayout.decode_encode _ _, Spec.PackedLayout.encode_decode _ _⟩

theorem matrix_element {R C W V : Nat}
    (packed : BitVec (matrixLayout R C W V).width) (r : Fin R) (c : Fin C) :
    (matrixLayout R C W V).decode packed r c =
      (Spec.PackedLayout.pair (.bits W) (.bits V)).decode
        (BitVec.extractLsb' (r.val * (C * (V + W)) + c.val * (V + W)) (V + W) packed) :=
  Spec.PackedLayout.matrix_at _ _ _ _ _ _

#kernel_checked matrix_codec
#kernel_checked matrix_element
#kernel_checked Spec.field_extent
#kernel_checked Spec.extract_nested
#kernel_checked Spec.PackedLayout.encode_injective
#kernel_checked Spec.PackedLayout.array_zero
#kernel_checked Spec.PackedLayout.mux_refines
#kernel_checked Spec.PackedLayout.register_refines
#kernel_checked Spec.PackedLayout.register_run_refines
''';

String _binding(LeanModel model, _LayoutRegister dut) {
  final t = model.topName;
  final child = model.definitions
      .singleWhere((d) => identical(d.result.module, dut.register))
      .name;
  final count = dut.rows * dut.cols;
  final qWidth = model.topDefinition.result.widthExpressionOf('q');
  final childElements = model.definitions
      .singleWhere((d) => identical(d.result.module, dut.register))
      .result
      .modelStateElements;
  final leaves = dut.register.q.arrayElements;
  String state(Logic leaf) => childElements.entries
      .singleWhere((e) => identical(e.value, leaf.srcConnection))
      .key;
  const parameters = '{W V : Nat}';
  return '''
$_layoutProofs

theorem ${t}_region $parameters :
    $t.Valid W V ↔ 0 < W ∧ 0 < V := by
  simp only [$t.Valid, $child.Valid]
  omega

def $t.layout (W V : Nat) := matrixLayout ${dut.rows} ${dut.cols} W V

def $t.unpack $parameters (packed : BitVec $qWidth) : ($t.layout W V).Value :=
  ($t.layout W V).decode (BitVec.cast (by simp [$t.layout, matrixLayout, Spec.PackedLayout.width] <;> omega) packed)

def $child.view $parameters (s : $child.State W V) : ($t.layout W V).Value :=
  $t.unpack ($child.moore s).q

theorem ${child}_typed_step $parameters (s : $child.State W V)
    (clk en reset : BitVec 1) (d : BitVec $qWidth) :
    $child.view ($child.step s clk d en reset) =
      ($t.layout W V).registerNext ($child.view s) ($t.unpack d)
        ($t.layout W V).zero (en == 1#1) (reset == 1#1) := by
  bv1_cases <;> simp (disch := omega) [${model.unfoldNames.join(', ')},
    $child.view, $t.unpack, Spec.PackedLayout.registerNext, Spec.PackedLayout.zero,
    Nat.add_assoc, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

theorem ${child}_typed_run $parameters (s : $child.State W V)
    (inputs : List ($child.In W V)) :
    $child.view ($child.runState s inputs) =
      inputs.foldl (fun state i => ($t.layout W V).registerNext state ($t.unpack i.d)
        ($t.layout W V).zero (i.en == 1#1) (i.reset == 1#1)) ($child.view s) := by
  exact Spec.runState_refines ($child.stepIn (W := W) (V := V))
    (fun state i => ($t.layout W V).registerNext state ($t.unpack i.d)
      ($t.layout W V).zero (i.en == 1#1) (i.reset == 1#1)) $child.view
    (fun s i => ${child}_typed_step s i.clk i.en i.reset i.d) s inputs

theorem ${t}_mux $parameters (s : $t.State W V) (clk reset enable select : BitVec 1)
    (a b : BitVec $qWidth) :
    $t.unpack ($t.out s clk reset enable select a b).selected =
      ($t.layout W V).muxValue (select == 1#1) ($t.unpack b) ($t.unpack a) := by
  bv1_cases <;> simp (disch := omega) [${model.unfoldNames.join(', ')},
    $t.unpack, Spec.PackedLayout.muxValue, Nat.add_assoc,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

def $t.view $parameters (s : $t.State W V) : ($t.layout W V).Value :=
  $t.unpack ($t.moore s).q

theorem ${t}_typed_step $parameters (s : $t.State W V) (clk reset enable select : BitVec 1)
    (a b : BitVec $qWidth) :
    $t.view ($t.step s clk reset enable select a b) =
      ($t.layout W V).registerNext ($t.view s)
        (($t.layout W V).muxValue (select == 1#1) ($t.unpack b) ($t.unpack a))
        ($t.layout W V).zero (enable == 1#1) (reset == 1#1) := by
  bv1_cases <;> simp (disch := omega) [${model.unfoldNames.join(', ')},
    $t.view, $t.unpack, Spec.PackedLayout.registerNext, Spec.PackedLayout.zero,
    Spec.PackedLayout.muxValue, Nat.add_assoc, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

theorem ${t}_typed_run $parameters (s : $t.State W V) (inputs : List ($t.In W V)) :
    $t.view ($t.runState s inputs) =
      inputs.foldl (fun state i => ($t.layout W V).registerNext state
        (($t.layout W V).muxValue (i.select == 1#1) ($t.unpack i.b) ($t.unpack i.a))
        ($t.layout W V).zero (i.enable == 1#1) (i.reset == 1#1)) ($t.view s) := by
  exact Spec.runState_refines ($t.stepIn (W := W) (V := V))
    (fun state i => ($t.layout W V).registerNext state
      (($t.layout W V).muxValue (i.select == 1#1) ($t.unpack i.b) ($t.unpack i.a))
      ($t.layout W V).zero (i.enable == 1#1) (i.reset == 1#1)) $t.view
    (fun s i => ${t}_typed_step s i.clk i.reset i.enable i.select i.a i.b) s inputs

${[
    for (var index = 0; index < count; index++)
      for (final (label, leaf) in [
        ('data', leaves[index].data),
        ('tag', leaves[index].tag)
      ])
        '''
theorem ${child}_${label}_$index $parameters (s : $child.State W V)
    (clk en reset : BitVec 1) (d : BitVec $qWidth) :
    ($child.step s clk d en reset).${state(leaf)} =
      if reset = 1#1 then 0#${label == 'data' ? 'W' : 'V'}
      else if en = 1#1 then BitVec.extractLsb'
        ($index * (V + W) ${label == 'tag' ? '+ W' : ''}) ${label == 'data' ? 'W' : 'V'} d
      else s.${state(leaf)} := by
  simp [${model.unfoldNames.join(', ')}, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.mul_add, Nat.add_mul, Nat.succ_mul]
#kernel_checked ${child}_${label}_$index
'''
  ].join('\n')}

#kernel_checked ${t}_region
#kernel_checked ${t}_mux
#kernel_checked ${t}_typed_step
#kernel_checked ${t}_typed_run
#kernel_checked ${child}_typed_step
#kernel_checked ${child}_typed_run
''';
}

String _symbolicBinding(LeanModel model) {
  final t = model.topName;
  final width = model.topDefinition.result.widthExpressionOf('q');
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final unfold = model.unfoldNames.join(', ');
  return '''
$_layoutProofs
theorem ${t}_symbolic_region {R C W V : Nat} :
    $t.Valid R C W V ↔ 0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨hr, hc, hw, hv⟩
    have hsum : 0 < W + V := by omega
    have hp := Nat.mul_pos hr (Nat.mul_pos hc hsum)
    have hsum' : 0 < V + W := by omega
    have hp' := Nat.mul_pos hr (Nat.mul_pos hc hsum')
    simp only [$regions]
    omega
def $t.layout (R C W V : Nat) := matrixLayout R C W V
def $t.unpack {R C W V : Nat} (bits : BitVec $width) : ($t.layout R C W V).Value :=
  ($t.layout R C W V).decode
    (BitVec.cast (by simp [$t.layout, matrixLayout, Spec.PackedLayout.width,
      Nat.add_comm, Nat.mul_assoc]) bits)
def $t.view {R C W V : Nat} (s : $t.State R C W V) : ($t.layout R C W V).Value :=
  $t.unpack ($t.moore s).q

theorem ${t}_symbolic_mux {R C W V : Nat} (s : $t.State R C W V)
    (clk reset enable select : BitVec 1) (a b : BitVec $width) :
    $t.unpack ($t.out s clk reset enable select a b).selected =
      ($t.layout R C W V).muxValue (select == 1#1) ($t.unpack b) ($t.unpack a) := by
  bv1_cases <;> simp [$unfold, $t.unpack, Spec.PackedLayout.muxValue]

theorem ${t}_symbolic_step {R C W V : Nat} (s : $t.State R C W V)
    (clk reset enable select : BitVec 1) (a b : BitVec $width) :
    $t.view ($t.step s clk reset enable select a b) =
      ($t.layout R C W V).registerNext ($t.view s)
        (($t.layout R C W V).muxValue (select == 1#1) ($t.unpack b) ($t.unpack a))
        ($t.layout R C W V).zero (enable == 1#1) (reset == 1#1) := by
  bv1_cases <;> simp [$unfold, $t.view, $t.unpack, Spec.PackedLayout.registerNext,
    Spec.PackedLayout.muxValue, Spec.PackedLayout.zero]

theorem ${t}_symbolic_run {R C W V : Nat} (s : $t.State R C W V)
    (inputs : List ($t.In R C W V)) :
    $t.view ($t.runState s inputs) =
      inputs.foldl (fun state i => ($t.layout R C W V).registerNext state
        (($t.layout R C W V).muxValue (i.select == 1#1) ($t.unpack i.b) ($t.unpack i.a))
        ($t.layout R C W V).zero (i.enable == 1#1) (i.reset == 1#1)) ($t.view s) := by
  exact Spec.runState_refines $t.stepIn
    (fun state i => ($t.layout R C W V).registerNext state
      (($t.layout R C W V).muxValue (i.select == 1#1) ($t.unpack i.b) ($t.unpack i.a))
      ($t.layout R C W V).zero (i.enable == 1#1) (i.reset == 1#1))
    $t.view (fun s i => ${t}_symbolic_step s i.clk i.reset i.enable i.select i.a i.b) s inputs

theorem ${t}_symbolic_fields {R C W V : Nat} (bits : BitVec $width)
    (r : Fin R) (c : Fin C) :
    $t.unpack bits r c =
      (Spec.PackedLayout.pair (.bits W) (.bits V)).decode
        (BitVec.extractLsb'
          (r.val * (C * (V + W)) + c.val * (V + W)) (V + W) bits) := by
  exact Spec.PackedLayout.matrix_at _ _ _ _ _ _

#kernel_checked ${t}_symbolic_region
#kernel_checked ${t}_symbolic_mux
#kernel_checked ${t}_symbolic_step
#kernel_checked ${t}_symbolic_run
#kernel_checked ${t}_symbolic_fields
''';
}

String _symbolicFourBinding(LeanModel model, _LayoutRegister dut) {
  final t = model.topName;
  final width = model.topDefinition.result.widthExpressionOf('q');
  String field(Module parent, Module child) => model.definitions
      .singleWhere((d) => identical(d.result.module, parent))
      .result
      .modelStateElements
      .entries
      .singleWhere((e) => identical(e.value, child))
      .key;
  final path = '${identical(model.top, dut) ? '' : '${field(model.top, dut)}.'}'
      '${field(dut, dut.register)}.';
  final unfold = model.unfoldNames
      .where((name) => !name.startsWith('Rohd.LV.'))
      .join(', ');
  return '''
def $t.eventView {R C W V : Nat} (s : $t.State R C W V) : Spec.FourEvent.State $width :=
  ⟨s.${path}previous_clk, ($t.moore s).q⟩
def $t.eventInput {R C W V : Nat} (i : $t.In R C W V) : Spec.FourEvent.Input $width :=
  ⟨i.clk, ⟨LV.mux i.select i.a i.b, i.enable, i.reset, LV.ofBV 0#$width⟩⟩
theorem ${t}_symbolic_four_step {R C W V : Nat} (s : $t.State R C W V)
    (i : $t.In R C W V) :
    $t.eventView ($t.stepIn s i) = Spec.FourEvent.rtlNext true ($t.eventView s) ($t.eventInput i) := by
  simp [$t.eventView, $t.eventInput, $t.stepIn, $t.cycleIn, $unfold,
    Spec.FourEvent.rtlNext, Spec.FourRegister.rtlNext, Spec.FourRegister.tree, Spec.IfTree.rtl]
theorem ${t}_symbolic_four_run {R C W V : Nat} (s : $t.State R C W V)
    (inputs : List ($t.In R C W V)) :
    $t.eventView ($t.runState s inputs) =
      inputs.foldl (fun state i => Spec.FourEvent.rtlNext true state ($t.eventInput i)) ($t.eventView s) := by
  exact Spec.runState_refines $t.stepIn
    (fun state i => Spec.FourEvent.rtlNext true state ($t.eventInput i))
    $t.eventView ${t}_symbolic_four_step s inputs
#kernel_checked ${t}_symbolic_four_step
#kernel_checked ${t}_symbolic_four_run
''';
}

class _ArrayUse extends Module {
  _ArrayUse(_Matrix a, {required bool readElement, bool envelope = false})
      : super(definitionName: 'ArrayUse_Read${readElement}_E$envelope') {
    if (envelope) {
      final bundle = addTypedInput('bundle', LogicStructure([a]));
      a = bundle.elements.first as _Matrix;
    } else {
      a = addTypedInput('a', a);
    }
    if (readElement) {
      addOutput('q', width: a.arrayElements.first.dataWidth) <=
          a.arrayElements.first.data;
    } else {
      final q = addTypedOutput('q', a.clone);
      for (final (index, entry) in q.arrayElements.indexed) {
        entry <= a.arrayElements[a.arrayElements.length - 1 - index];
      }
    }
  }
}

class _ArrayWire extends Module {
  _Matrix get q => output('q') as _Matrix;

  _ArrayWire(_Matrix a)
      : super(definitionName: 'ArrayWire_R${a.dimensions.join("_")}') {
    a = addTypedInput('a', a);
    addTypedOutput('q', a.clone) <= a;
  }
}

class _IndexedRead extends Module {
  final int row;
  final int col;
  late final _Matrix source;
  _ArrayWire? child;

  _IndexedRead(int rows, int cols, int w, int v, this.row, this.col,
      {String boundary = 'input', _Matrix? dataIn})
      : super(
            definitionName: 'IndexedRead_R${rows}_C${cols}_W${w}_V$v'
                '_I${row}_J${col}_$boundary') {
    var a =
        dataIn ?? _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name));
    if (boundary == 'envelope') {
      a = addTypedInput('bundle', LogicStructure([a])).elements.first
          as _Matrix;
    } else {
      a = addTypedInput('a', a);
    }
    if (boundary == 'child') {
      child = _ArrayWire(a);
      source = child!.q;
    } else {
      source = a;
    }
    final selected = source.arrayElements[row * cols + col];
    addOutput('data', width: w) <= selected.data;
    addOutput('tag', width: v) <= selected.tag;
  }

  _Entry get selected => source.arrayElements[row * source.dimensions[1] + col];
}

class _IndexedHarness extends Module {
  late final _IndexedRead child;

  _IndexedHarness(int rows, int cols, int w, int v, int row, int col)
      : super(
            definitionName: 'IndexedHarness_R${rows}_C${cols}_W${w}_V$v'
                '_I${row}_J$col') {
    final a = addTypedInput(
        'a', _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name)));
    child = _IndexedRead(rows, cols, w, v, row, col, dataIn: a);
    addOutput('data', width: w) <= child.output('data');
    addOutput('tag', width: v) <= child.output('tag');
  }
}

LeanParameterization? _indexedParameters(Module module) {
  if (module is! _IndexedRead &&
      module is! _IndexedHarness &&
      module is! _ArrayWire) {
    return null;
  }
  final arrays = [
    for (final port in [...module.inputs.values, ...module.outputs.values])
      if (port is _Matrix)
        port
      else if (port is LogicStructure)
        ...port.elements.whereType<_Matrix>()
  ];
  final first = arrays.first;
  return LeanParameterization(values: {
    'R': first.dimensions[0],
    'C': first.dimensions[1],
    'W': first.arrayElements.first.dataWidth,
    'V': first.arrayElements.first.tagWidth,
    if (module is _IndexedRead) ...{'I': module.row, 'J': module.col},
    if (module is _IndexedHarness) ...{
      'I': module.child.row,
      'J': module.child.col
    }
  }, widths: {
    for (final array in arrays) ..._widths(array)
  }, arrayDimensions: {
    for (final array in arrays) array: [_r, _c]
  }, arrayIndices: {
    if (module is _IndexedRead) module.selected: [_i, _j]
  }, children: {
    if (module is _IndexedRead && module.child != null)
      module.child!: {'R': _r, 'C': _c, 'W': _w, 'V': _v},
    if (module is _IndexedHarness)
      module.child: {'R': _r, 'C': _c, 'W': _w, 'V': _v, 'I': _i, 'J': _j}
  });
}

String _indexedBinding(LeanModel model, {required bool fourState}) {
  final t = model.topName;
  final port = model.top.inputs.keys.single;
  final width = model.topDefinition.result.widthExpressionOf(port);
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final unfold = model.unfoldNames.join(', ');
  final ty = fourState ? 'LV' : 'BitVec';
  return '''
theorem ${t}_index_region {R C W V I J : Nat} :
    $t.Valid R C W V I J ↔
      0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V ∧ I < R ∧ J < C := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨hr, hc, hw, hv, hi, hj⟩
    have hp := Nat.mul_pos hr (Nat.mul_pos hc (show 0 < V + W by omega))
    simp only [$regions]
    omega

theorem ${t}_index_projection {R C W V I J : Nat} (a : $ty $width) :
    ($t (I := I) (J := J) a).data =
      ${fourState ? 'LV.extract' : "BitVec.extractLsb'"} (I * (C * (V + W)) + J * (V + W)) W a ∧
    ($t (I := I) (J := J) a).tag =
      ${fourState ? 'LV.extract' : "BitVec.extractLsb'"} (I * (C * (V + W)) + J * (V + W) + W) V a := by
  simp [$unfold, Nat.add_assoc]
#kernel_checked ${t}_index_region
#kernel_checked ${t}_index_projection
theorem ${t}_index_boundary :
    $t.Valid 2 3 1 1 1 2 ∧
      ¬ $t.Valid 2 3 1 1 2 0 ∧ ¬ $t.Valid 2 3 1 1 0 3 := by
  rw [${t}_index_region, ${t}_index_region, ${t}_index_region]
  decide
#kernel_checked ${t}_index_boundary
${fourState ? '' : '''
theorem ${t}_index_extent {R C W V I J : Nat} (hi : I < R) (hj : J < C) :
    I * (C * (V + W)) + J * (V + W) + (V + W) ≤ R * (C * (V + W)) :=
  Spec.matrix_extent ⟨I, hi⟩ ⟨J, hj⟩ (V + W)
#kernel_checked ${t}_index_extent

theorem ${t}_index_typed {R C W V I J : Nat} (a : BitVec $width)
    (hi : I < R) (hj : J < C) :
    (($t (I := I) (J := J) a).data, ($t (I := I) (J := J) a).tag) =
      (Spec.PackedLayout.array R (.array C (.pair (.bits W) (.bits V)))).decode
        a ⟨I, hi⟩ ⟨J, hj⟩ := by
  refine Eq.trans ?_ (Spec.PackedLayout.matrix_at
    (.pair (.bits W) (.bits V)) R C a ⟨I, hi⟩ ⟨J, hj⟩).symm
  simp only [Spec.PackedLayout.decode, Spec.PackedLayout.width]
  rw [(${t}_index_projection a).1, (${t}_index_projection a).2]
  rw [Spec.extract_nested _ _ _ _ _ (by omega),
    Spec.extract_nested _ _ _ _ _ (by omega)]
  simp
  rfl
#kernel_checked ${t}_index_typed
'''}
''';
}

class _RuntimeArrayRead extends Module {
  _RuntimeArrayRead(_Matrix array, Logic index)
      : super(
            definitionName: 'RuntimeArrayRead_D${array.dimensions.join("_")}'
                '_W${array.elementWidth}_K${index.width}') {
    array = addTypedInput('array', array);
    index = addInput('index', index, width: index.width);
    final child = ArrayIndex<_Entry>(array, index);
    addTypedOutput('selected', array.arrayElements.first.clone) <=
        child.selected;
  }
}

class _RuntimeMatrixRead extends Module {
  _RuntimeMatrixRead(_Matrix array, Logic row, Logic column)
      : super(
            definitionName: 'RuntimeMatrixRead_D${array.dimensions.join("_")}'
                '_W${array.elementWidth}_R${row.width}_C${column.width}') {
    array = addTypedInput('array', array);
    row = addInput('row', row, width: row.width);
    column = addInput('column', column, width: column.width);
    final child = ArrayIndex<_Entry>.matrix(array, row, column);
    addTypedOutput('selected', array.arrayElements.first.clone) <=
        child.selected;
  }
}

LeanParameterization? _runtimeParameters(Module module) {
  if (module is! ArrayIndex<_Entry> &&
      module is! _RuntimeArrayRead &&
      module is! _RuntimeMatrixRead) {
    return null;
  }
  final array = module.input('array') as _Matrix;
  final selected = module.output('selected') as _Entry;
  return LeanParameterization(values: {
    'R': array.dimensions[0],
    'C': array.dimensions[1],
    'W': array.arrayElements.first.dataWidth,
    'V': array.arrayElements.first.tagWidth,
    if (module.inputs.containsKey('index'))
      'K': module.input('index').width
    else ...{
      'KR': module.input('row').width,
      'KC': module.input('column').width
    }
  }, widths: {
    ..._widths(array),
    selected.data: _w,
    selected.tag: _v,
    if (module.inputs.containsKey('index'))
      module.input('index'): _k
    else ...{module.input('row'): _kr, module.input('column'): _kc}
  }, arrayDimensions: {
    array: [_r, _c]
  });
}

String _runtimeMatrixBinding(LeanModel model, {required bool fourState}) {
  final t = model.topName;
  final width = model.topDefinition.result.widthExpressionOf('array');
  final unfold = model.unfoldNames.join(', ');
  final ty = fourState ? 'LV' : 'BitVec';
  return '''
theorem ${t}_matrix_region {R C W V KR KC : Nat} :
    $t.Valid R C W V KR KC ↔
      0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V ∧ 0 < KR ∧ 0 < KC ∧
        R ≤ 2 ^ KR ∧ C ≤ 2 ^ KC := by
  constructor
  · intro h
    simp only [$t.Valid] at h
    omega
  · rintro ⟨hr, hc, hw, hv, hkr, hkc, hrows, hcols⟩
    have hp := Nat.mul_pos hr (Nat.mul_pos hc (show 0 < V + W by omega))
    simp only [$t.Valid]
    omega

theorem ${t}_matrix_binding {R C W V KR KC : Nat}
    (array : $ty $width) (row : $ty KR) (column : $ty KC) :
    ($t array row column).selected =
      Spec.matrixIndex${fourState ? 'Four' : ''} (w := V + W) R C array row column := by
  simp [$unfold]
#kernel_checked ${t}_matrix_region
#kernel_checked ${t}_matrix_binding
${fourState ? '''
theorem ${t}_matrix_selected {R C W V KR KC : Nat}
    (array : LV $width) (row : LV KR) (column : LV KC)
    (knownRow : row.known = true) (knownColumn : column.known = true)
    (hr : row.val.toNat < R) (hc : column.val.toNat < C) :
    ($t array row column).selected =
      LV.extract (row.val.toNat * (C * (V + W)) + column.val.toNat * (V + W))
        (V + W) array := by
  rw [${t}_matrix_binding]
  exact Spec.matrixIndexFour_selected array row column knownRow knownColumn hr hc

theorem ${t}_matrix_invalid {R C W V KR KC : Nat}
    (array : LV $width) (row : LV KR) (column : LV KC)
    (invalid : row.known = false ∨ column.known = false ∨
      R ≤ row.val.toNat ∨ C ≤ column.val.toNat) :
    ($t array row column).selected = LV.allX (V + W) := by
  rw [${t}_matrix_binding]
  exact Spec.matrixIndexFour_invalid array row column invalid
#kernel_checked ${t}_matrix_selected
#kernel_checked ${t}_matrix_invalid
''' : '''
theorem ${t}_matrix_typed {R C W V KR KC : Nat}
    (array : BitVec $width) (row : BitVec KR) (column : BitVec KC)
    (hr : row.toNat < R) (hc : column.toNat < C) :
    (Spec.PackedLayout.pair (.bits W) (.bits V)).decode
      ($t array row column).selected =
      (Spec.PackedLayout.array R (.array C (.pair (.bits W) (.bits V)))).decode
        array ⟨row.toNat, hr⟩ ⟨column.toNat, hc⟩ := by
  rw [${t}_matrix_binding]
  simpa only [Spec.PackedLayout.width] using
    Spec.matrixIndex_typed (.pair (.bits W) (.bits V)) R C array row column hr hc
#kernel_checked ${t}_matrix_typed
'''}
#kernel_checked Spec.matrix_extent
#kernel_checked Spec.matrixIndex_flatten
#kernel_checked Spec.matrixIndexFour_ofBV
''';
}

String _runtimeBinding(LeanModel model, {required bool fourState}) {
  final t = model.topName;
  final width = model.topDefinition.result.widthExpressionOf('array');
  final unfold = model.unfoldNames.join(', ');
  final ty = fourState ? 'LV' : 'BitVec';
  return '''
theorem ${t}_runtime_region {R C W V K : Nat} :
    $t.Valid R C W V K ↔
      0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V ∧ 0 < K ∧ R * C ≤ 2 ^ K := by
  constructor
  · intro h
    simp only [$t.Valid] at h
    omega
  · rintro ⟨hr, hc, hw, hv, hk, hcount⟩
    have hp := Nat.mul_pos hr (Nat.mul_pos hc (show 0 < V + W by omega))
    have hp' := Nat.mul_pos (Nat.mul_pos hr hc) (show 0 < V + W by omega)
    simp only [$t.Valid]
    omega

theorem ${t}_runtime_binding {R C W V K : Nat} (array : $ty $width) (index : $ty K) :
    ($t array index).selected = Spec.${fourState ? 'arrayIndexFour' : 'arrayIndex'}
      (w := V + W) (R * C) array index := by
  simp [$unfold]
#kernel_checked ${t}_runtime_region
#kernel_checked ${t}_runtime_binding
${fourState ? '''
theorem ${t}_runtime_selected {R C W V K : Nat}
    (array : LV $width) (index : LV K)
    (known : index.known = true) (bounded : index.val.toNat < R * C) :
    ($t array index).selected =
      LV.extract (index.val.toNat * (V + W)) (V + W) array := by
  rw [${t}_runtime_binding]
  exact Spec.arrayIndexFour_selected array index known bounded

theorem ${t}_runtime_invalid {R C W V K : Nat}
    (array : LV $width) (index : LV K)
    (invalid : index.known = false ∨ R * C ≤ index.val.toNat) :
    ($t array index).selected = LV.allX (V + W) := by
  rw [${t}_runtime_binding]
  rcases invalid with h | h
  · exact Spec.arrayIndexFour_unknown array index h
  · exact Spec.arrayIndexFour_outside array index h
#kernel_checked ${t}_runtime_selected
#kernel_checked ${t}_runtime_invalid
''' : '''
theorem ${t}_runtime_typed {R C W V K : Nat}
    (array : BitVec ((R * C) * (V + W))) (index : BitVec K)
    (bounded : index.toNat < R * C) :
    (Spec.PackedLayout.pair (.bits W) (.bits V)).decode
      ($t (R := R) (C := C) (W := W) (V := V)
        (BitVec.cast (by simp [Spec.PackedLayout.width, Nat.mul_assoc]) array) index).selected =
      (Spec.PackedLayout.array (R * C) (.pair (.bits W) (.bits V))).decode
        array ⟨index.toNat, bounded⟩ := by
  rw [${t}_runtime_binding]
  simpa only [Spec.arrayIndex, bounded, ite_true, BitVec.extractLsb'_cast,
    Spec.PackedLayout.width] using
    Spec.arrayIndex_typed (.pair (.bits W) (.bits V)) (R * C) array index bounded
#kernel_checked ${t}_runtime_typed
'''}
#kernel_checked Spec.arrayIndex_extent
#kernel_checked Spec.arrayIndexFour_ofBV
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Independent axis widths must bound each dimension, not just the flattened
  // address space. All layout and address parameters remain quantified.
  test('per-axis runtime indexing binds typed and four-state matrix families',
      () async {
    final checks = LeanChecks();
    for (final fourState in [false, true]) {
      for (final nested in [false, true]) {
        final array = _Matrix([2, 3], ({name}) => _Entry(8, 3, name: name));
        final model = await leanModelOf(
            nested
                ? _RuntimeMatrixRead(array, Logic(), Logic(width: 2))
                : ArrayIndex<_Entry>.matrix(array, Logic(), Logic(width: 2)),
            synthesizer: LeanSynthesizer(
                fourState: fourState,
                invalidConstantsAsZero: !fourState,
                parameterization: _runtimeParameters));
        checks.add(model, _runtimeMatrixBinding(model, fourState: fourState),
            imports: const ['Rohd.Spec.ArrayIndex']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Every small coordinate pair includes overflow columns whose naive
  // flattened address would still be inside the next row. Wide indices
  // exercise high bits without machine-integer conversion or truncation.
  test('per-axis runtime indexing replays raw values and independent bounds',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      for (final (rows, cols, w, v, kr, kc) in [
        (1, 1, 1, 2, 1, 1),
        (2, 2, 8, 3, 1, 1),
        (2, 3, 8, 3, 2, 2),
        (3, 2, 65, 7, 2, 2),
        (2, 3, 3, 1, 65, 66)
      ]) {
        final array =
            _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name));
        final dut = nested
            ? _RuntimeMatrixRead(array, Logic(width: kr), Logic(width: kc))
            : ArrayIndex<_Entry>.matrix(
                array, Logic(width: kr), Logic(width: kc));
        final model = await leanModelOf(dut,
            synthesizer: LeanSynthesizer(
                fourState: true, parameterization: _runtimeParameters));
        final events = <Map<String, LogicValue>>[];
        final expected = <Map<String, LogicValue>>[];
        final states = [
          LogicValue.zero,
          LogicValue.one,
          LogicValue.x,
          LogicValue.z
        ];
        List<LogicValue> addresses(int size, int width) => [
              if (width <= 2)
                for (var i = 0; i < 1 << width; i++) LogicValue.ofInt(i, width)
              else ...[
                LogicValue.ofInt(0, width),
                LogicValue.ofInt(size - 1, width),
                LogicValue.ofInt(size, width),
                LogicValue.ofBigInt(BigInt.one << (width - 1), width)
              ],
              LogicValue.filled(width, LogicValue.x),
              LogicValue.filled(width, LogicValue.z)
            ];
        for (var seed = 0; seed < 4; seed++) {
          final values = [
            for (var i = 0; i < rows * cols; i++)
              [
                LogicValue.filled(w, states[(seed + i) % 4]),
                LogicValue.filled(v, states[(seed + i + 1) % 4])
              ].rconcat()
          ];
          for (final row in addresses(rows, kr)) {
            for (final column in addresses(cols, kc)) {
              events.add(
                  {'array': values.rconcat(), 'row': row, 'column': column});
              final valid = row.isValid &&
                  column.isValid &&
                  row.toBigInt() < BigInt.from(rows) &&
                  column.toBigInt() < BigInt.from(cols);
              expected.add({
                'selected': valid
                    ? values[row.toInt() * cols + column.toInt()]
                    : LogicValue.filled(w + v, LogicValue.x)
              });
            }
          }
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

  // (0, C) must not select (1, 0), even though its naive flattened index
  // is legal. The counterexample concerns actual generated hardware.
  test('per-axis runtime indexing rejects cross-row aliasing', () async {
    final model = await leanModelOf(
        ArrayIndex<_Entry>.matrix(
            _Matrix([2, 3], ({name}) => _Entry(1, 1, name: name)),
            Logic(),
            Logic(width: 2)),
        synthesizer: LeanSynthesizer(
            fourState: true, parameterization: _runtimeParameters));
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_column_alias :
    ($t (R := 2) (C := 3) (W := 1) (V := 1) (KR := 1) (KC := 2)
      (LV.ofBV 64#12) (LV.ofBV 0#1) (LV.ofBV 3#2)).selected =
        LV.extract 6 2 (LV.ofBV 64#12) := by
  decide
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('decide'));
    expect(result.output, isNot(contains('failed to synthesize')));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });

  // The runtime index width is independent of every layout parameter. The
  // count-capacity constraint prevents truncating case labels at powers of two.
  test('runtime array selection binds symbolic typed and dual-rail families',
      () async {
    final checks = LeanChecks();
    for (final fourState in [false, true]) {
      for (final nested in [false, true]) {
        final array = _Matrix([2, 3], ({name}) => _Entry(8, 3, name: name));
        final model = await leanModelOf(
            nested
                ? _RuntimeArrayRead(array, Logic(width: 3))
                : ArrayIndex<_Entry>(array, Logic(width: 3)),
            synthesizer: LeanSynthesizer(
                fourState: fourState,
                invalidConstantsAsZero: !fourState,
                parameterization: _runtimeParameters));
        checks.add(model, _runtimeBinding(model, fourState: fourState),
            imports: const ['Rohd.Spec.ArrayIndex']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Two-state invalid-index zeros are an explicit abstraction, not a proof
  // that the real four-state hardware returns a known zero outside the array.
  test('runtime array selection requires explicit two-state abstraction',
      () async {
    final dut = ArrayIndex<_Entry>(
        _Matrix([1, 1], ({name}) => _Entry(1, 1, name: name)), Logic());
    await expectLater(
        leanModelOf(dut,
            synthesizer: LeanSynthesizer(parameterization: _runtimeParameters)),
        throwsA(isA<LeanSynthesisException>().having(
            (e) => e.message, 'message', contains('invalidConstantsAsZero'))));
  });

  // The actual generated selector cannot turn an illegal runtime address
  // into a known zero, even when the input itself is completely known.
  test('runtime array selection rejects a false invalid-address value',
      () async {
    final model = await leanModelOf(
        ArrayIndex<_Entry>(
            _Matrix([1, 1], ({name}) => _Entry(1, 1, name: name)), Logic()),
        synthesizer: LeanSynthesizer(
            fourState: true, parameterization: _runtimeParameters));
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_invalid_value :
    ($t (R := 1) (C := 1) (W := 1) (V := 1) (K := 1)
      (LV.ofBV 3#2) (LV.ofBV 1#1)).selected = LV.ofBV 0#2 := by
  decide
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('decide'));
    expect(result.output, isNot(contains('failed to synthesize')));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });

  // Sweep every representable address, including invalid addresses, while
  // preserving raw X/Z payloads. Unknown indices must never become zero.
  test('runtime array selection replays raw payload and exceptional indices',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      for (final (rows, cols, w, v, k) in [
        (1, 1, 1, 2, 1),
        (2, 2, 8, 3, 2),
        (2, 3, 8, 3, 3),
        (3, 2, 65, 7, 4),
        (1, 2, 3, 1, 65)
      ]) {
        final array =
            _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name));
        final dut = nested
            ? _RuntimeArrayRead(array, Logic(width: k))
            : ArrayIndex<_Entry>(array, Logic(width: k));
        final model = await leanModelOf(dut,
            synthesizer: LeanSynthesizer(
                fourState: true, parameterization: _runtimeParameters));
        final events = <Map<String, LogicValue>>[];
        final expected = <Map<String, LogicValue>>[];
        final states = [
          LogicValue.zero,
          LogicValue.one,
          LogicValue.x,
          LogicValue.z
        ];
        for (var seed = 0; seed < 4; seed++) {
          final values = [
            for (var i = 0; i < rows * cols; i++)
              [
                LogicValue.filled(w, states[(seed + i) % 4]),
                LogicValue.filled(v, states[(seed + i + 1) % 4])
              ].rconcat()
          ];
          for (final index in [
            if (k <= 4)
              for (var i = 0; i < 1 << k; i++) LogicValue.ofInt(i, k)
            else ...[
              LogicValue.ofInt(0, k),
              LogicValue.ofInt(rows * cols - 1, k),
              LogicValue.ofInt(rows * cols, k),
              LogicValue.ofBigInt(BigInt.one << (k - 1), k)
            ],
            LogicValue.filled(k, LogicValue.x),
            LogicValue.filled(k, LogicValue.z)
          ]) {
            events.add({'array': values.rconcat(), 'index': index});
            expected.add({
              'selected':
                  index.isValid && index.toBigInt() < BigInt.from(values.length)
                      ? values[index.toInt()]
                      : LogicValue.filled(w + v, LogicValue.x)
            });
          }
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

  // Generator coordinates, including the final legal element, stay symbolic
  // through input bundles and child-output boundaries in both value domains.
  test('symbolic indexed reads bind bounded coordinates across hierarchy',
      () async {
    final checks = LeanChecks();
    for (final fourState in [false, true]) {
      for (final boundary in ['input', 'envelope', 'child', 'nested']) {
        final model = await leanModelOf(
            boundary == 'nested'
                ? _IndexedHarness(2, 3, 8, 3, 1, 2)
                : _IndexedRead(2, 3, 8, 3, 1, 2, boundary: boundary),
            synthesizer: LeanSynthesizer(
                fourState: fourState, parameterization: _indexedParameters));
        checks.add(model, _indexedBinding(model, fourState: fourState),
            imports: const ['Rohd.Spec.Layouts']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Patterned raw rails across elements make a wrong stride or field offset
  // observable; no X/Z values are coerced to two-state observations.
  test('symbolic indexed reads replay singleton and nonsquare raw payloads',
      () async {
    final checks = LeanChecks();
    for (final boundary in ['input', 'envelope', 'child', 'nested']) {
      for (final (rows, cols, w, v) in [
        (1, 1, 1, 2),
        (2, 3, 8, 3),
        (3, 2, 65, 7)
      ]) {
        final dut = boundary == 'nested'
            ? _IndexedHarness(rows, cols, w, v, rows - 1, cols - 1)
            : _IndexedRead(rows, cols, w, v, rows - 1, cols - 1,
                boundary: boundary);
        final model = await leanModelOf(dut,
            synthesizer: LeanSynthesizer(
                fourState: true, parameterization: _indexedParameters));
        final events = <Map<String, LogicValue>>[];
        final expected = <Map<String, LogicValue>>[];
        final states = [
          LogicValue.zero,
          LogicValue.one,
          LogicValue.x,
          LogicValue.z
        ];
        for (var seed = 0; seed < states.length; seed++) {
          final fields = <LogicValue>[];
          for (var index = 0; index < rows * cols; index++) {
            fields
              ..add(LogicValue.filled(w, states[(seed + index) % 4]))
              ..add(LogicValue.filled(v, states[(seed + index + 1) % 4]));
          }
          events.add({dut.inputs.keys.single: fields.rconcat()});
          expected.add({'data': fields[fields.length - 2], 'tag': fields.last});
        }
        final rtl = systemVerilogFourState(dut, events);
        if (rtl == null) {
          markTestSkipped('Icarus Verilog (iverilog) not found.');
          return;
        }
        final rohd = await rohdEventTrace(dut, events);
        expect(rtl, expected);
        expect(rohd, expected);
        for (final (index, input) in events.indexed) {
          model.addVector(input, rtl[index]);
        }
        checks.add(model, model.vectorGuards());
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Even well-formed seed-equal widths cannot excuse an incorrect coordinate,
  // scalar-field annotation, missing annotation or unused extra selection.
  test('symbolic indexed reads reject invalid coordinate declarations',
      () async {
    for (final failure in [
      'rank',
      'coordinate',
      'field',
      'missing',
      'unused'
    ]) {
      final dut = _IndexedRead(2, 3, 8, 3, 1, 2);
      LeanParameterization? parameters(Module module) {
        final base = _indexedParameters(module);
        if (!identical(module, dut)) {
          return base;
        }
        return LeanParameterization(
            values: base!.values,
            widths: base.widths,
            arrayDimensions: base.arrayDimensions,
            arrayIndices: {
              if (failure != 'missing')
                failure == 'field' ? dut.selected.data : dut.selected:
                    failure == 'rank'
                        ? [_i]
                        : failure == 'coordinate'
                            ? [_j, _i]
                            : [_i, _j],
              if (failure == 'unused') dut.source.arrayElements.first: [_i, _j]
            });
      }

      final message = switch (failure) {
        'rank' => 'rank',
        'coordinate' => 'does not match',
        'unused' => 'not in this model',
        _ => 'unroll its seed shape'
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

  // The actual selected output, not just a schema formula, distinguishes
  // the correct column stride from a seed-equal row-stride substitution.
  test('symbolic indexed reads reject false hardware stride from square seed',
      () async {
    final model = await leanModelOf(_IndexedRead(2, 2, 1, 1, 1, 0),
        synthesizer: LeanSynthesizer(parameterization: _indexedParameters));
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_index_stride :
    ($t (R := 2) (C := 3) (W := 1) (V := 1) (I := 1) (J := 0) 64#12).data =
      BitVec.extractLsb' (1 * (2 * (1 + 1))) 1 64#12 := by
  decide
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('decide'));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });

  // Counts change the actual typed-array hierarchy, while every theorem keeps
  // R, C, W and V independent and quantifies over all fields and input runs.
  test('symbolic matrix dimensions bind whole-array mux and register families',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      for (final (rows, cols, w, v) in [
        (1, 1, 1, 2),
        (2, 3, 8, 3),
        (3, 2, 65, 7)
      ]) {
        final model = await leanModelOf(
            nested
                ? _LayoutHarness(rows, cols, w, v, Logic())
                : _LayoutRegister(rows, cols, w, v),
            synthesizer:
                LeanSynthesizer(parameterization: _symbolicParameters));
        final register = model.definitions
            .singleWhere((d) => d.result.module is FlipFlop<_Matrix>);
        expect(register.result.modelStateElements, hasLength(1),
            reason: 'One symbolic array state, not seed-sized leaf state.');
        checks.add(model, _symbolicBinding(model),
            imports: const ['Rohd.Spec.Layouts']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // The packed state is dual-rail even when counts and field widths all vary.
  // Clock history must be retained through both hierarchy levels.
  test('symbolic matrix dimensions retain four-state event histories',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final top = nested
          ? _LayoutHarness(2, 3, 8, 3, Logic())
          : _LayoutRegister(2, 3, 8, 3);
      final dut = top is _LayoutHarness ? top.child : top as _LayoutRegister;
      final model = await leanModelOf(top,
          synthesizer: LeanSynthesizer(
              eventDriven: true,
              fourState: true,
              parameterization: _symbolicParameters));
      checks.add(model, _symbolicFourBinding(model, dut),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // X/Z payloads span different fields and elements; controls settle before
  // each edge. Invalid clocks retain the deliberate RTL/ROHD difference.
  test('symbolic arrays replay raw four-state capture poison and recovery',
      () async {
    final checks = LeanChecks();
    for (final (rows, cols, w, v) in [
      (1, 1, 1, 2),
      (2, 3, 8, 3),
      (3, 2, 65, 7)
    ]) {
      final width = rows * cols * (w + v);
      final zero = LogicValue.filled(width, LogicValue.zero);
      final one = LogicValue.filled(width, LogicValue.one);
      final x = LogicValue.filled(width, LogicValue.x);
      final z = LogicValue.filled(width, LogicValue.z);
      final mixed = [
        for (var index = 0; index < rows * cols; index++) ...[
          LogicValue.filled(w, index.isEven ? LogicValue.z : LogicValue.one),
          LogicValue.filled(v, index.isEven ? LogicValue.x : LogicValue.z)
        ]
      ].rconcat();
      _Matrix matrix() =>
          _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name))..put(0);
      final dut = _LayoutRegister(rows, cols, w, v,
          clock: Logic()..put(0),
          reset: Logic()..put(0),
          enable: Logic()..put(0),
          select: Logic()..put(0),
          a: matrix(),
          b: matrix());
      final model = await leanModelOf(dut,
          synthesizer: LeanSynthesizer(
              eventDriven: true,
              fourState: true,
              parameterization: _symbolicParameters));
      final events = <Map<String, LogicValue>>[];
      var current = {
        'clk': LogicValue.zero,
        'reset': LogicValue.zero,
        'enable': LogicValue.zero,
        'select': LogicValue.zero,
        'a': zero,
        'b': zero
      };
      int event(Map<String, LogicValue> change) {
        current = {...current, ...change};
        events.add(current);
        return events.length - 1;
      }

      event({});
      event({'reset': LogicValue.one});
      event({'clk': LogicValue.one});
      event({'clk': LogicValue.zero});
      event({
        'reset': LogicValue.zero,
        'enable': LogicValue.one,
        'select': LogicValue.one,
        'a': mixed,
        'b': one
      });
      final captured = event({'clk': LogicValue.one});
      final changedData = event({'a': zero});
      event({'enable': LogicValue.zero});
      event({'clk': LogicValue.zero});
      final stalled = event({'clk': LogicValue.one});
      event({'clk': LogicValue.zero});
      event({'enable': LogicValue.one});
      final invalid = event({'clk': LogicValue.x});
      event({'clk': LogicValue.zero});
      event({'reset': LogicValue.one});
      final recovered = event({'clk': LogicValue.one});
      event({'clk': LogicValue.zero});
      event({'reset': LogicValue.zero, 'a': one});
      event({'clk': LogicValue.one});

      final rtl = systemVerilogFourState(dut, events);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      final rohd = await rohdEventTrace(dut, events);
      expect(rtl.first['q'], x);
      expect(rohd.first['q'], z);
      for (final trace in [rtl, rohd]) {
        for (final index in [captured, changedData, stalled]) {
          expect(trace[index]['q'], mixed);
        }
        expect(trace[recovered]['q'], zero);
        expect(trace.last['q'], one);
      }
      expect(rtl[invalid]['q'], zero);
      expect(rohd[invalid]['q'], x);
      final guards = StringBuffer();
      String literal(LogicValue value) =>
          LeanSynthesizer.fourStateLiteral(value);
      var prior = z;
      var previousClock = LogicValue.zero;
      for (final (index, input) in events.indexed) {
        model.addVector(input, rtl[index]);
        expect(rohd[index]['selected'], rtl[index]['selected']);
        final selected = input[input['select']!.toInt() == 1 ? 'a' : 'b']!;
        guards.writeln('#guard (Spec.FourEvent.rohdNext true'
            ' ⟨${literal(previousClock)}, ${literal(prior)}⟩'
            ' ⟨${literal(input['clk']!)}, ⟨${literal(selected)},'
            ' ${literal(input['enable']!)}, ${literal(input['reset']!)},'
            ' (LV.ofBV 0#$width)⟩⟩).value = ${literal(rohd[index]['q']!)}');
        prior = rohd[index]['q']!;
        previousClock = input['clk']!;
      }
      final binding = _symbolicFourBinding(model, dut);
      checks.add(model, '$binding\n${model.vectorGuards()}\n$guards',
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Seed-equal dimensions and field widths must not justify swaps. Element
  // reads/permutations are deliberately not given all-count certificates.
  test('symbolic array annotations reject seed-only structural claims',
      () async {
    for (final failure in [
      'rank',
      'dimension',
      'nonuniform',
      'child swap',
      'read',
      'nested read',
      'permutation',
      'unused'
    ]) {
      final Module dut;
      if (failure == 'read' ||
          failure == 'nested read' ||
          failure == 'permutation') {
        dut = _ArrayUse(_Matrix([2, 2], ({name}) => _Entry(8, 8, name: name)),
            readElement: failure != 'permutation',
            envelope: failure == 'nested read');
      } else {
        dut = _LayoutHarness(2, 2, 8, 8, Logic());
      }
      LeanParameterization? parameters(Module module) {
        final base = _symbolicParameters(module);
        final arrays = [
          for (final port in [
            ...module.inputs.values,
            ...module.outputs.values
          ])
            if (port is _Matrix)
              port
            else if (port is LogicStructure)
              ...port.elements.whereType<_Matrix>()
        ];
        final first = arrays.firstOrNull;
        if (base == null && module is! _ArrayUse) {
          return null;
        }
        final widths = {
          ...?base?.widths,
          if (module is _ArrayUse)
            for (final array in arrays) ..._widths(array)
        };
        if (identical(module, dut) && failure == 'nonuniform') {
          widths[first!.arrayElements.last.data] = _v;
          widths[first.arrayElements.last.tag] = _w;
        }
        return LeanParameterization(
            values: base?.values ?? {'R': 2, 'C': 2, 'W': 8, 'V': 8},
            widths: widths,
            arrayDimensions: {
              for (final array in arrays)
                array: identical(module, dut) && failure == 'rank'
                    ? [_r]
                    : identical(module, dut) && failure == 'dimension'
                        ? [_r + const LeanWidthExpr.constant(1), _c]
                        : [_r, _c],
              if (identical(module, dut) && failure == 'unused')
                _Matrix([2, 2], ({name}) => _Entry(8, 8, name: name)): [_r, _c]
            },
            children: {
              for (final entry in (base?.children ?? {}).entries)
                entry.key: identical(module, dut) && failure == 'child swap'
                    ? {'R': _c, 'C': _r, 'W': _w, 'V': _v}
                    : entry.value
            });
      }

      final message = switch (failure) {
        'rank' => 'rank',
        'dimension' => 'does not match',
        'nonuniform' => 'dependent-width',
        'child swap' => 'symbolic array dimensions',
        'unused' => 'not in this model',
        _ => 'unroll its seed shape'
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

  // A non-square witness distinguishes the column-dependent row stride from
  // the seed-equal R/C stride that could otherwise hide an offset error.
  test('symbolic matrix bindings reject a row-stride substitution', () async {
    final model = await leanModelOf(_LayoutRegister(2, 3, 1, 1),
        synthesizer: LeanSynthesizer(parameterization: _symbolicParameters));
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
${_symbolicBinding(model)}
theorem false_row_stride :
    (($t.unpack (R := 2) (C := 3) (W := 1) (V := 1) 64#12)
      ⟨1, by omega⟩ ⟨0, by omega⟩).1 = BitVec.extractLsb' (1 * (2 * (1 + 1))) 1 64#12 := by
  change (1#1 : BitVec 1) = 0#1
  decide
''', imports: const ['Rohd.Spec.Layouts'])).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('decide'));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });

  // Counts/dimensions are arbitrary in the codec theorem; every generated
  // hardware topology is independently bound with symbolic field widths.
  test('typed matrix layouts bind mux and enabled resettable flops', () async {
    final checks = LeanChecks();
    for (final (rows, cols, w, v) in [
      (1, 1, 1, 2),
      (1, 2, 8, 3),
      (2, 2, 65, 7)
    ]) {
      final dut = _LayoutRegister(rows, cols, w, v);
      final model = await leanModelOf(dut,
          synthesizer: LeanSynthesizer(parameterization: _parameters));
      checks.add(model, _binding(model, dut),
          imports: const ['Rohd.Spec.Layouts']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Distinct per-field values catch row/column and field swaps. Inputs keep
  // changing while disabled; reset must win even when enable is low.
  test('typed matrix layouts replay mux capture hold reset and hierarchy',
      () async {
    final checks = LeanChecks();
    for (final symbolic in [false, true]) {
      for (final nested in [false, true]) {
        for (final (rows, cols, w, v) in [
          (1, 1, 1, 2),
          if (symbolic) (2, 3, 8, 3) else (1, 2, 8, 3),
          if (symbolic) (3, 2, 65, 7) else (2, 2, 65, 7)
        ]) {
          final clock = SimpleClockGenerator(10).clk;
          final model = await leanModelOf(
              nested
                  ? _LayoutHarness(rows, cols, w, v, clock)
                  : _LayoutRegister(rows, cols, w, v, clock: clock),
              synthesizer: LeanSynthesizer(
                  parameterization:
                      symbolic ? _symbolicParameters : _parameters));
          final width = rows * cols * (w + v);
          final dataMask = (BigInt.one << w) - BigInt.one;
          final tagMask = (BigInt.one << v) - BigInt.one;
          BigInt packed(int seed) {
            var result = BigInt.zero;
            for (var index = 0; index < rows * cols; index++) {
              final data =
                  (BigInt.from(seed + index * 3) ^ (BigInt.one << (w - 1))) &
                      dataMask;
              final tag = BigInt.from(seed * 5 + index) & tagMask;
              result |= (data | (tag << w)) << (index * (w + v));
            }
            return result;
          }

          var expected = BigInt.zero;
          var held = 0;
          var captured = 0;
          var resetWhileDisabled = 0;
          final guards = await leanCosimTrace(model, clock, (cycle) {
            if (cycle > 1) {
              final previous = model.vectors.last;
              final reset = previous.inputs['reset']!.toInt() == 1;
              final enable = previous.inputs['enable']!.toInt() == 1;
              final select = previous.inputs['select']!.toInt() == 1;
              final selected = previous.inputs[select ? 'a' : 'b']!.toBigInt();
              expect(previous.outputs['selected']!.toBigInt(), selected);
              if (reset) {
                expected = BigInt.zero;
                if (!enable) {
                  resetWhileDisabled++;
                }
              } else if (enable) {
                expected = selected;
                captured++;
              } else {
                held++;
              }
              expect(model.top.output('q').value.toBigInt(), expected,
                  reason:
                      'Entire typed state after sampling cycle ${cycle - 1}.');
              final q = model.top.output('q') as _Matrix;
              for (final (index, entry) in q.arrayElements.indexed) {
                final bits = expected >> (index * (w + v));
                expect(entry.data.value.toBigInt(), bits & dataMask);
                expect(entry.tag.value.toBigInt(), (bits >> w) & tagMask);
              }
            }
            model
              ..driveInput('reset',
                  LogicValue.ofInt(cycle < 2 || cycle == 12 ? 1 : 0, 1))
              ..driveInput(
                  'enable', LogicValue.ofInt(cycle % 3 == 0 ? 0 : 1, 1))
              ..driveInput('select', LogicValue.ofInt(cycle % 2, 1))
              ..driveInput('a', LogicValue.ofBigInt(packed(cycle + 1), width))
              ..driveInput('b', LogicValue.ofBigInt(packed(cycle + 17), width));
          }, cycles: 24);
          expect(held, greaterThan(0));
          expect(captured, greaterThan(0));
          expect(resetWhileDisabled, greaterThan(0));
          checks.add(model, guards, suffix: 'Replay');
          expectSystemVerilogAgrees(model, clk: clock);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // Equal concrete field widths must not justify moving the data field into
  // the tag's position. The false claim is well-typed for all symbolic widths.
  test('typed layout binding rejects a swapped field offset', () async {
    final dut = _LayoutRegister(1, 2, 8, 8);
    final model = await leanModelOf(dut,
        synthesizer: LeanSynthesizer(parameterization: _parameters));
    final child = model.definitions
        .singleWhere((d) => identical(d.result.module, dut.register));
    final field = child.result.modelStateElements.entries
        .singleWhere((e) => identical(
            e.value, dut.register.q.arrayElements.first.data.srcConnection))
        .key;
    final t = child.name;
    final width = child.result.widthExpressionOf('q');
    final result = await (LeanChecks()..add(model, '''
theorem bad_data_offset {W V : Nat} (s : $t.State W V)
    (clk : BitVec 1) (d : BitVec $width) :
    ($t.step s clk d 1#1 0#1).$field = BitVec.extractLsb' W W d := by
  simp [${model.unfoldNames.join(', ')}]
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('unsolved goals'));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });
}
