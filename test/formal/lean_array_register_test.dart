// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_array_register_test.dart
// Symbolic array transport across resettable register event histories.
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
  _Kernel(_Entry data, {bool constantData = false})
      : super(
            definitionName: 'RegisterKernel_W${data.w}_V${data.v}'
                '_Constant$constantData') {
    data = addTypedInput('dataIn', data);
    final result = addTypedOutput('result', data.clone);
    result.data <= (constantData ? Const(1, width: data.w) : ~data.data);
    result.tag <= data.tag;
  }
}

class _TransformRegister extends Module {
  final bool asynchronous;
  final bool activeLow;
  final bool wrongReset;
  final bool mapped;
  final bool constantData;
  final List<ArrayMap<_Entry>> maps = [];
  late final FlipFlop<_Matrix> source;
  late final FlipFlop<_Matrix> target;

  _TransformRegister(
      Logic clk, Logic reset, Logic enable, _Matrix data, _Matrix resetValue,
      {required this.asynchronous,
      required this.activeLow,
      this.wrongReset = false,
      this.mapped = false,
      this.constantData = false})
      : super(
            definitionName: 'TransformRegister_D${data.dimensions.join("_")}'
                '_W${data.elementWidth}_A${asynchronous}_L$activeLow'
                '_Bad${wrongReset}_Map${mapped}_Constant$constantData') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    enable = addInput('enable', enable);
    data = addTypedInput('data', data);
    resetValue = addTypedInput('resetValue', resetValue);
    final resetSignal = activeLow ? ~reset : reset;
    _Matrix transform(_Matrix value) {
      if (!mapped) {
        return value.transpose();
      }
      final map = ArrayMap<_Entry>(
          value, (entry) => _Kernel(entry, constantData: constantData));
      maps.add(map);
      return map.mapped as _Matrix;
    }

    final dataView = transform(data);
    final dataT = addTypedOutput('dataT', dataView.clone);
    dataT <= dataView;
    final resetT = addTypedOutput('resetT', dataView.clone);
    resetT <= (wrongReset ? resetValue : transform(resetValue));
    source = FlipFlop<_Matrix>(clk, data,
        en: enable,
        reset: resetSignal,
        resetValue: resetValue,
        asyncReset: asynchronous);
    target = FlipFlop<_Matrix>(clk, dataT,
        en: enable,
        reset: resetSignal,
        resetValue: resetT,
        asyncReset: asynchronous);
    final registered = addTypedOutput('registered', data.clone);
    registered <= source.q;
    addTypedOutput('registerTransform', dataView.clone) <=
        transform(registered);
    addTypedOutput('transformRegister', dataView.clone) <= target.q;
  }
}

class _Harness extends Module {
  late final _TransformRegister child;

  _Harness(
      Logic clk, Logic reset, Logic enable, _Matrix data, _Matrix resetValue,
      {required bool asynchronous,
      required bool activeLow,
      bool mapped = false,
      bool constantData = false})
      : super(
            definitionName:
                'TransformRegisterHarness_Map${mapped}_Constant$constantData') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    enable = addInput('enable', enable);
    data = addTypedInput('data', data);
    resetValue = addTypedInput('resetValue', resetValue);
    child = _TransformRegister(clk, reset, enable, data, resetValue,
        asynchronous: asynchronous,
        activeLow: activeLow,
        mapped: mapped,
        constantData: constantData);
    for (final entry in child.outputs.entries) {
      final port = entry.value as _Matrix;
      addTypedOutput(entry.key, port.clone) <= port;
    }
  }
}

LeanParameterization? _parameters(Module module) {
  if (module is _Kernel) {
    final input = module.input('dataIn') as _Entry;
    final output = module.output('result') as _Entry;
    return LeanParameterization(values: {
      'W': input.w,
      'V': input.v
    }, widths: {
      input.data: _w,
      input.tag: _v,
      output.data: _w,
      output.tag: _v
    });
  }
  if (module is! _TransformRegister &&
      module is! _Harness &&
      module is! ArrayMap<_Entry> &&
      module is! FlipFlop<_Matrix>) {
    return null;
  }
  final arrays = [...module.inputs.values, ...module.outputs.values]
      .whereType<_Matrix>()
      .toList();
  final data = arrays.first;
  final entry = data.arrayElements.first;
  final mapped = module is _TransformRegister && module.mapped ||
      module is _Harness && module.child.mapped;
  return LeanParameterization(values: {
    'R': data.dimensions[0],
    'C': data.dimensions[1],
    'W': entry.w,
    'V': entry.v
  }, widths: {
    for (final array in arrays)
      for (final entry in array.arrayElements) ...{
        entry.data: _w,
        entry.tag: _v
      }
  }, arrayDimensions: {
    for (final array in arrays)
      array: !mapped &&
              const [
                'dataT',
                'resetT',
                'registerTransform',
                'transformRegister'
              ].contains(array.name)
          ? [_c, _r]
          : [_r, _c]
  }, arrayTransposes: {
    if (module is _TransformRegister && !module.mapped) ...{
      module.output('dataT') as _Matrix: module.input('data') as _Matrix,
      if (!module.wrongReset)
        module.output('resetT') as _Matrix:
            module.input('resetValue') as _Matrix,
      module.output('registerTransform') as _Matrix:
          module.output('registered') as _Matrix
    }
  }, children: {
    if (module is _TransformRegister) ...{
      module.source: {'R': _r, 'C': _c, 'W': _w, 'V': _v},
      module.target: {
        'R': mapped ? _r : _c,
        'C': mapped ? _c : _r,
        'W': _w,
        'V': _v
      },
      for (final map in module.maps) map: {'R': _r, 'C': _c, 'W': _w, 'V': _v}
    },
    if (module is ArrayMap<_Entry>)
      for (final kernel in module.elementModules) kernel: {'W': _w, 'V': _v},
    if (module is _Harness) module.child: {'R': _r, 'C': _c, 'W': _w, 'V': _v}
  });
}

String _binding(LeanModel model, _TransformRegister dut) {
  final t = model.topName;
  final rawName = model.topDefinition.result.synthNameOf;
  LeanDefinition definition(Module module) => model.definitions
      .singleWhere((d) => rawName(d.result.module) == rawName(module));
  String field(Module parent, Module child) => definition(parent)
      .result
      .modelStateElements
      .entries
      .singleWhere((e) => identical(e.value, child))
      .key;
  final prefix = identical(model.top, dut) ? '' : '${field(model.top, dut)}.';
  String stateView(FlipFlop<_Matrix> register) {
    final fields = definition(register).result.modelStateElements.entries;
    final value = fields.singleWhere((e) => e.value is _Matrix).key;
    final clock = fields
        .singleWhere(
            (e) => e.value is Logic && (e.value as Logic).name == 'clk')
        .key;
    final path = '$prefix${field(dut, register)}.';
    var reset = 'LV.ofBV 0#1';
    if (dut.asynchronous) {
      final history = fields
          .singleWhere(
              (e) => e.value is Logic && (e.value as Logic).name == 'reset')
          .key;
      reset = 's.$path$history';
    }
    return '⟨s.$path$clock, $reset, s.$path$value⟩';
  }

  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final unfold = [
    '$t.stepIn',
    '$t.cycleIn',
    ...model.unfoldNames.where((name) => !name.startsWith('Rohd.LV.')),
    for (final definition in model.definitions)
      if (definition.isSequential) '${definition.name}.init'
  ].join(', ');
  final reset = dut.activeLow ? 'LV.not i.reset' : 'i.reset';
  final async = dut.asynchronous;
  final targetWidth = dut.mapped ? 'R * (C * (V + W))' : 'C * (R * (V + W))';
  final transform = '$t.transform (R := R) (C := C) (W := W) (V := V)';
  final transformUnfold = [
    '$t.transform',
    if (dut.mapped) ...[
      'elementTransform',
      'Spec.matrixMapFour',
      'Spec.mapFieldsFour',
      'LV.extract',
      'LV.append',
      'LV.not'
    ]
  ].join(', ');
  return '''
${dut.mapped ? '''
def elementTransform {W V : Nat} (bits : LV (V + W)) : LV (V + W) :=
  LV.append (LV.extract W V bits) ${dut.constantData ? '(LV.ofBV 1#W)' : '(LV.not (LV.extract 0 W bits))'}
''' : ''}
def $t.transform {R C W V : Nat} (bits : LV (R * (C * (V + W)))) :
    LV ($targetWidth) :=
  ${dut.mapped ? 'Spec.matrixMapFour R C (elementTransform (W := W) (V := V)) bits' : 'Spec.transposeFieldsFour R C bits'}

${dut.constantData ? '' : '''
theorem ${t}_transform_allX {R C W V : Nat} :
    ($transform) (LV.allX (R * (C * (V + W)))) = LV.allX ($targetWidth) := by
${dut.mapped ? '''
  apply Spec.matrixMapFour_allX
  have low : BitVec.extractLsb' 0 W (BitVec.allOnes (V + W)) = BitVec.allOnes W :=
    Spec.extract_allOnes _ _ _ (by omega)
  have high : BitVec.extractLsb' W V (BitVec.allOnes (V + W)) = BitVec.allOnes V :=
    Spec.extract_allOnes _ _ _ (by omega)
  apply LV.ext <;> simp [elementTransform, LV.allX, LV.extract, LV.append, LV.not, low, high]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < W <;> simp [BitVec.getLsbD_append, BitVec.getElem_append, hi, h]
''' : '''
  exact Spec.ArrayRegister.transpose_allX
'''}
'''}

theorem ${t}_region {R C W V : Nat} :
    $t.Valid R C W V ↔ 0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨hr, hc, hw, hv⟩
    have hs : 0 < V + W := by omega
    have hrc := Nat.mul_pos hr (Nat.mul_pos hc hs)
    have hcr := Nat.mul_pos hc (Nat.mul_pos hr hs)
    simp only [$regions]
    omega

def $t.sourceState {R C W V : Nat} (s : $t.State R C W V) :
    Spec.FourAsync.State (R * (C * (V + W))) := ${stateView(dut.source)}
def $t.targetState {R C W V : Nat} (s : $t.State R C W V) :
    Spec.FourAsync.State ($targetWidth) := ${stateView(dut.target)}
def $t.sample {R C W V : Nat} (i : $t.In R C W V) :
    Spec.FourEvent.Input (R * (C * (V + W))) :=
  ⟨i.clk, ⟨i.data, i.enable, $reset, i.resetValue⟩⟩
def $t.Related {R C W V : Nat} (s : $t.State R C W V) : Prop :=
  $t.targetState s = Spec.ArrayRegister.mapState ($transform) ($t.sourceState s)

theorem ${t}_source_event {R C W V : Nat} (s : $t.State R C W V) (i : $t.In R C W V) :
    $t.sourceState ($t.stepIn s i) =
      Spec.FourPipeline.stageNext true $async true ($t.sourceState s) ($t.sample i) := by
  simp [$t.sourceState, $t.sample, $unfold, Spec.FourPipeline.stageNext,
    Spec.FourAsync.rtlNext, Spec.FourAsync.triggered, Spec.FourEvent.rtlNext,
    Spec.FourRegister.rtlNext, Spec.FourRegister.tree, Spec.IfTree.rtl]

theorem ${t}_target_event {R C W V : Nat} (s : $t.State R C W V) (i : $t.In R C W V) :
    $t.targetState ($t.stepIn s i) =
      Spec.FourPipeline.stageNext true $async true ($t.targetState s)
        (Spec.ArrayRegister.mapInput ($transform) ($t.sample i)) := by
  simp [$t.targetState, $t.sample, $unfold, Spec.ArrayRegister.mapInput,
    Spec.FourPipeline.stageNext, Spec.FourAsync.rtlNext, Spec.FourAsync.triggered,
    Spec.FourEvent.rtlNext, Spec.FourRegister.rtlNext, Spec.FourRegister.tree,
    Spec.IfTree.rtl, LV.cast, $transformUnfold]

theorem ${t}_outputs {R C W V : Nat} (s : $t.State R C W V) :
    ($t.moore s).registerTransform =
      ($transform) ($t.sourceState s).value ∧
    ($t.moore s).transformRegister = ($t.targetState s).value := by
  simp [$t.sourceState, $t.targetState, $unfold, LV.cast, $transformUnfold]

theorem ${t}_related_step {R C W V : Nat} (s : $t.State R C W V) (i : $t.In R C W V)
    (related : $t.Related s) : $t.Related ($t.stepIn s i) := by
  unfold $t.Related at *
  rw [${t}_source_event, ${t}_target_event, related]
  exact (Spec.ArrayRegister.rtl_next_map ($transform)
    $async true ($t.sourceState s) ($t.sample i)).symm

${dut.constantData ? '' : '''
theorem ${t}_related_init {R C W V : Nat} : $t.Related ($t.init (R := R) (C := C) (W := W) (V := V)) := by
  simp [$t.Related, $t.sourceState, $t.targetState, $unfold, Spec.ArrayRegister.mapState,
    ${t}_transform_allX]
'''}

theorem ${t}_related_run {R C W V : Nat} (s : $t.State R C W V) (related : $t.Related s)
    (events : List ($t.In R C W V)) : $t.Related ($t.runState s events) := by
  induction events generalizing s with
  | nil => exact related
  | cons i rest ih =>
    simpa only [$t.runState, List.foldl_cons] using
      ih ($t.stepIn s i) (${t}_related_step s i related)

theorem ${t}_run_equivalent_from_related {R C W V : Nat} (s : $t.State R C W V)
    (related : $t.Related s) (events : List ($t.In R C W V)) :
    ($t.moore ($t.runState s events)).registerTransform =
      ($t.moore ($t.runState s events)).transformRegister := by
  have related := ${t}_related_run s related events
  rcases ${t}_outputs ($t.runState s events) with ⟨hs, ht⟩
  rw [hs, ht]
  exact (congrArg Spec.FourAsync.State.value related).symm

def $t.resetPrefix {R C W V : Nat} (i : $t.In R C W V) : List ($t.In R C W V) :=
  [{i with clk := LV.ofBV 0#1, reset := LV.ofBV ${dut.activeLow ? '1' : '0'}#1},
   {i with clk := LV.ofBV 0#1, reset := LV.ofBV ${dut.activeLow ? '0' : '1'}#1},
   {i with clk := LV.ofBV 1#1, reset := LV.ofBV ${dut.activeLow ? '0' : '1'}#1}]

theorem ${t}_reset_related {R C W V : Nat} (s : $t.State R C W V) (i : $t.In R C W V) :
    $t.Related ($t.runState s ($t.resetPrefix i)) := by
  unfold $t.Related
  simp only [$t.resetPrefix, $t.runState, List.foldl_cons, List.foldl_nil,
    ${t}_source_event, ${t}_target_event]
  simp [$t.sample, Spec.ArrayRegister.mapInput, Spec.ArrayRegister.mapState,
    Spec.FourPipeline.stageNext, Spec.FourAsync.rtlNext, Spec.FourAsync.triggered,
    Spec.FourEvent.rtlNext, Spec.FourRegister.rtlNext, Spec.FourRegister.tree,
    Spec.IfTree.rtl, LV.edge_known, LV.isTrue]

theorem ${t}_reset_run_equivalent {R C W V : Nat} (s : $t.State R C W V)
    (i : $t.In R C W V) (events : List ($t.In R C W V)) :
    ($t.moore ($t.runState ($t.runState s ($t.resetPrefix i)) events)).registerTransform =
      ($t.moore ($t.runState ($t.runState s ($t.resetPrefix i)) events)).transformRegister :=
  ${t}_run_equivalent_from_related _ (${t}_reset_related s i) events

${dut.constantData ? '' : '''
theorem ${t}_run_equivalent {R C W V : Nat} (events : List ($t.In R C W V)) :
    ($t.moore ($t.runState $t.init events)).registerTransform =
      ($t.moore ($t.runState $t.init events)).transformRegister :=
  ${t}_run_equivalent_from_related _ ${t}_related_init events
#kernel_checked ${t}_related_init
#kernel_checked ${t}_run_equivalent
#kernel_checked ${t}_transform_allX
'''}
#kernel_checked ${t}_region
#kernel_checked ${t}_source_event
#kernel_checked ${t}_target_event
#kernel_checked ${t}_outputs
#kernel_checked ${t}_related_step
#kernel_checked ${t}_related_run
#kernel_checked ${t}_run_equivalent_from_related
#kernel_checked ${t}_reset_related
#kernel_checked ${t}_reset_run_equivalent
#kernel_checked Spec.ArrayRegister.next_map_iff
#kernel_checked Spec.ArrayRegister.rtl_run_map
#kernel_checked Spec.ArrayRegister.run_map_safe
#kernel_checked Spec.ArrayRegister.rtl_run_after_recovery
#kernel_checked Spec.ArrayRegister.run_safe_after_recovery
#kernel_checked Spec.mapFieldsFour_allX_iff
#kernel_checked Spec.ArrayRegister.matrixMap_run
#kernel_checked Spec.ArrayRegister.run_after_recovery
#kernel_checked Spec.ArrayRegister.transpose_run
#kernel_checked Spec.ArrayRegister.sampled_map
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Both state trajectories must use the same event controls and transport
  // dynamic reset payloads, with independent matrix dimensions and fields.
  test('array register transport binds arbitrary resettable event histories',
      () async {
    final checks = LeanChecks();
    for (final (asynchronous, mapped, constantData) in [
      for (final asynchronous in [false, true])
        for (final (mapped, constantData) in [
          (false, false),
          (true, false),
          (true, true)
        ])
          (asynchronous, mapped, constantData)
    ]) {
      for (final activeLow in [false, true]) {
        for (final nested in [false, true]) {
          _Matrix matrix() =>
              _Matrix([2, 3], ({name}) => _Entry(8, 3, name: name));
          final dut = nested
              ? _Harness(Logic(), Logic(), Logic(), matrix(), matrix(),
                  asynchronous: asynchronous,
                  activeLow: activeLow,
                  mapped: mapped,
                  constantData: constantData)
              : _TransformRegister(
                  Logic(), Logic(), Logic(), matrix(), matrix(),
                  asynchronous: asynchronous,
                  activeLow: activeLow,
                  mapped: mapped,
                  constantData: constantData);
          final model = await leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  fourState: true,
                  eventDriven: true,
                  plainLocals: true,
                  parameterization: _parameters));
          checks.add(
              model,
              _binding(model,
                  dut is _Harness ? dut.child : dut as _TransformRegister),
              imports: const ['Rohd.Spec.ArrayRegister']);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // Inputs settle before edges. Unknown controls/triggers may distinguish
  // ROHD from RTL. An inversion map also changes initial Z storage to X;
  // reset establishes the state relation before testing transport in ROHD.
  test('array register transport replays reset poison and recovery', () async {
    final checks = LeanChecks();
    for (final (rows, cols, w, v) in [
      (1, 1, 1, 2),
      (2, 3, 8, 3),
      (3, 2, 65, 7)
    ]) {
      for (final (asynchronous, mapped) in [
        for (final asynchronous in [false, true])
          for (final mapped in [false, true]) (asynchronous, mapped)
      ]) {
        for (final activeLow in [false, true]) {
          final width = rows * cols * (w + v);
          final zero = LogicValue.ofInt(0, width);
          final inactive = activeLow ? LogicValue.one : LogicValue.zero;
          final asserted = activeLow ? LogicValue.zero : LogicValue.one;
          _Matrix matrix() =>
              _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name))
                ..put(0);
          final dut = _Harness(Logic()..put(0), Logic()..put(inactive),
              Logic()..put(0), matrix(), matrix(),
              asynchronous: asynchronous, activeLow: activeLow, mapped: mapped);
          final model = await leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  fourState: true,
                  eventDriven: true,
                  plainLocals: true,
                  parameterization: _parameters));
          final states = [
            LogicValue.zero,
            LogicValue.one,
            LogicValue.x,
            LogicValue.z
          ];
          LogicValue payload(int seed) => [
                for (var i = 0; i < rows * cols; i++)
                  [
                    LogicValue.filled(w, states[(seed + i) % 4]),
                    LogicValue.filled(v, states[(seed + i + 1) % 4])
                  ].rconcat()
              ].rconcat();
          LogicValue transform(LogicValue bits) {
            if (mapped) {
              return [
                for (var i = 0; i < rows * cols; i++)
                  [
                    ~bits.getRange(i * (w + v), i * (w + v) + w),
                    bits.getRange(i * (w + v) + w, (i + 1) * (w + v))
                  ].rconcat()
              ].rconcat();
            }
            return [
              for (var c = 0; c < cols; c++)
                for (var r = 0; r < rows; r++)
                  bits.getRange(
                      (r * cols + c) * (w + v), (r * cols + c + 1) * (w + v))
            ].rconcat();
          }

          final a = payload(3);
          final b = payload(1);
          final events = <Map<String, LogicValue>>[];
          var current = {
            'clk': LogicValue.zero,
            'reset': inactive,
            'enable': LogicValue.zero,
            'data': zero,
            'resetValue': zero
          };
          void event(Map<String, LogicValue> change) {
            current = {...current, ...change};
            events.add(current);
          }

          event({});
          event({'resetValue': a, 'data': b});
          event({'reset': asserted});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'resetValue': b});
          final heldReset = events.length - 1;
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'reset': inactive});
          event({'enable': LogicValue.one, 'data': a});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'enable': LogicValue.zero, 'data': b});
          event({'clk': LogicValue.one});
          final disabled = events.length - 1;
          event({'clk': LogicValue.zero});
          event({'enable': LogicValue.x});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'enable': LogicValue.one});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'clk': LogicValue.x});
          event({'clk': LogicValue.z});
          event({'clk': LogicValue.zero});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'reset': LogicValue.x});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'reset': inactive});
          event({'enable': LogicValue.z});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'enable': LogicValue.one, 'reset': asserted});
          event({'resetValue': zero, 'enable': LogicValue.x});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'reset': inactive});
          final rtl = systemVerilogFourState(dut, events);
          if (rtl == null) {
            markTestSkipped('Icarus Verilog (iverilog) not found.');
            return;
          }
          final rohd = await rohdEventTrace(dut, events);
          for (final (trace, rohdSemantics) in [(rtl, false), (rohd, true)]) {
            expect(trace[heldReset]['registered'], a,
                reason: 'Changing a held reset payload must not recapture.');
            expect(trace[disabled]['registered'], a);
            expect(trace.last['registered'], zero);
            for (final (j, output) in trace.indexed) {
              expect(output['dataT'], transform(events[j]['data']!));
              expect(output['resetT'], transform(events[j]['resetValue']!));
              expect(output['registerTransform'],
                  transform(output['registered']!));
              if (rohdSemantics && mapped && j < (asynchronous ? 2 : 3)) {
                expect(output['registered'],
                    LogicValue.filled(width, LogicValue.z));
                expect(output['transformRegister'],
                    LogicValue.filled(width, LogicValue.z));
                expect(output['transformRegister'],
                    isNot(output['registerTransform']),
                    reason: 'Inversion does not preserve initial Z storage.');
              } else {
                expect(output['transformRegister'], output['registerTransform'],
                    reason: 'async=$asynchronous low=$activeLow'
                        ' map=$mapped event=$j');
              }
            }
          }
          final guards = StringBuffer();
          String literal(LogicValue bits) =>
              LeanSynthesizer.fourStateLiteral(bits);
          var prior = LogicValue.filled(width, LogicValue.z);
          var previousClock = LogicValue.zero;
          var previousReset = LogicValue.zero;
          for (final (j, input) in events.indexed) {
            model.addVector(input, rtl[j]);
            final reset = activeLow ? ~input['reset']! : input['reset']!;
            guards.writeln('#guard (Spec.FourPipeline.stageNext false'
                ' $asynchronous true'
                ' ⟨${literal(previousClock)}, ${literal(previousReset)},'
                ' ${literal(prior)}⟩'
                ' ⟨${literal(input['clk']!)}, ⟨${literal(input['data']!)},'
                ' ${literal(input['enable']!)}, ${literal(reset)},'
                ' ${literal(input['resetValue']!)}⟩⟩).value ='
                ' ${literal(rohd[j]['registered']!)}');
            prior = rohd[j]['registered']!;
            previousClock = input['clk']!;
            previousReset = asynchronous ? reset : LogicValue.zero;
          }
          checks.add(model, '${model.vectorGuards()}\n$guards',
              imports: const ['Rohd.Spec.ArrayRegister']);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // Unknown payloads and ignored controls are safe. Poison matters only when
  // executed, and a later reset can repair an earlier correspondence failure.
  test('non-X-preserving maps obey exact event transport regions', () async {
    final checks = LeanChecks();
    for (final (rows, cols, w, v) in [
      (1, 1, 1, 2),
      (2, 3, 8, 3),
      (3, 2, 65, 7)
    ]) {
      for (final asynchronous in [false, true]) {
        for (final activeLow in [false, true]) {
          final width = rows * cols * (w + v);
          final zero = LogicValue.ofInt(0, width);
          final ones = LogicValue.filled(width, LogicValue.one);
          final unknown = LogicValue.filled(width, LogicValue.x);
          final undriven = LogicValue.filled(width, LogicValue.z);
          final inactive = activeLow ? LogicValue.one : LogicValue.zero;
          final asserted = activeLow ? LogicValue.zero : LogicValue.one;
          _Matrix matrix() =>
              _Matrix([rows, cols], ({name}) => _Entry(w, v, name: name))
                ..put(0);
          final dut = _Harness(Logic()..put(0), Logic()..put(inactive),
              Logic()..put(1), matrix(), matrix(),
              asynchronous: asynchronous,
              activeLow: activeLow,
              mapped: true,
              constantData: true);
          final model = await leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  fourState: true,
                  eventDriven: true,
                  plainLocals: true,
                  parameterization: _parameters));
          LogicValue transform(LogicValue bits) => [
                for (var i = 0; i < rows * cols; i++)
                  [
                    LogicValue.ofInt(1, w),
                    bits.getRange(i * (w + v) + w, (i + 1) * (w + v))
                  ].rconcat()
              ].rconcat();
          expect(transform(unknown), isNot(unknown));
          final events = <Map<String, LogicValue>>[];
          final poisons = <bool>[];
          var current = {
            'clk': LogicValue.zero,
            'reset': inactive,
            'enable': LogicValue.one,
            'data': zero,
            'resetValue': zero
          };
          void event(Map<String, LogicValue> change, {bool poison = false}) {
            current = {...current, ...change};
            events.add(current);
            poisons.add(poison);
          }

          event({});
          event({'reset': asserted, 'enable': LogicValue.x});
          event({'clk': LogicValue.one});
          final aligned = events.length - 1;
          event({'resetValue': ones});
          event({'clk': LogicValue.zero});
          event({'reset': inactive});
          event({'enable': LogicValue.one, 'data': undriven});
          event({'clk': LogicValue.one});
          event({'enable': LogicValue.x});
          event({'clk': LogicValue.zero});
          event({'clk': LogicValue.one}, poison: true);
          event({'clk': LogicValue.zero});
          event({'reset': asserted});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'reset': inactive, 'enable': LogicValue.one});
          event({'clk': LogicValue.x}, poison: true);
          event({'data': ones, 'enable': LogicValue.z});
          event({'reset': asserted}, poison: asynchronous);
          event({'clk': LogicValue.zero}, poison: true);
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'resetValue': zero});
          event({'reset': inactive});
          event({'enable': LogicValue.one, 'data': unknown});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'reset': LogicValue.x}, poison: asynchronous);
          event({'data': undriven});
          event({'clk': LogicValue.one}, poison: true);
          event({'clk': LogicValue.zero}, poison: asynchronous);
          event({'reset': asserted}, poison: asynchronous);
          event({'clk': LogicValue.one});

          final rtl = systemVerilogFourState(dut, events);
          if (rtl == null) {
            markTestSkipped('Icarus Verilog (iverilog) not found.');
            return;
          }
          final rohd = await rohdEventTrace(dut, events);
          final guards = StringBuffer();
          String literal(LogicValue bits) =>
              LeanSynthesizer.fourStateLiteral(bits);
          var source = undriven;
          var target = undriven;
          var clock = LogicValue.zero;
          var reset = LogicValue.zero;
          for (final (j, input) in events.indexed) {
            final reason = 'async=$asynchronous low=$activeLow'
                ' shape=$rows,$cols,$w,$v event=$j';
            final normalizedReset =
                activeLow ? ~input['reset']! : input['reset']!;
            String state(LogicValue value) =>
                '⟨${literal(clock)}, ${literal(reset)}, ${literal(value)}⟩';
            String sample({required bool mapped}) {
              LogicValue payload(String port) =>
                  mapped ? transform(input[port]!) : input[port]!;
              return '⟨${literal(input['clk']!)},'
                  ' ⟨${literal(payload('data'))},'
                  ' ${literal(input['enable']!)}, ${literal(normalizedReset)},'
                  ' ${literal(payload('resetValue'))}⟩⟩';
            }

            guards.writeln('#guard Spec.ArrayRegister.poisons'
                ' $asynchronous true ${state(source)} ${sample(mapped: false)}'
                ' = ${poisons[j]}');
            for (final (prior, mapped, port) in [
              (source, false, 'registered'),
              (target, true, 'transformRegister')
            ]) {
              guards.writeln('#guard (Spec.FourPipeline.stageNext false'
                  ' $asynchronous true ${state(prior)}'
                  ' ${sample(mapped: mapped)}).value'
                  ' = ${literal(rohd[j][port]!)}');
            }
            final output = rohd[j];
            expect(
                output['registerTransform'], transform(output['registered']!),
                reason: reason);
            if (transform(source) == target) {
              expect(output['registerTransform'] == output['transformRegister'],
                  !poisons[j],
                  reason: reason);
            }
            if (j >= aligned) {
              expect(rtl[j]['registerTransform'], rtl[j]['transformRegister'],
                  reason: reason);
            }
            model.addVector(input, rtl[j]);
            source = output['registered']!;
            target = output['transformRegister']!;
            clock = input['clk']!;
            reset = asynchronous ? normalizedReset : LogicValue.zero;
          }
          expect(rohd.last['registerTransform'], rohd.last['transformRegister'],
              reason: 'Known reset must restore correspondence.');
          checks.add(model, '${model.vectorGuards()}\n$guards',
              imports: const ['Rohd.Spec.ArrayRegister']);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // A non-X-preserving kernel fails even RTL initialization correspondence,
  // and a later invalid trigger breaks reset-aligned ROHD trajectories.
  test('mapped register transport rejects unsafe initialization and poison',
      () async {
    _Matrix matrix() =>
        _Matrix([1, 1], ({name}) => _Entry(1, 1, name: name))..put(0);
    final dut = _TransformRegister(
        Logic()..put(0), Logic()..put(0), Logic()..put(1), matrix(), matrix(),
        asynchronous: false,
        activeLow: false,
        mapped: true,
        constantData: true);
    final model = await leanModelOf(dut,
        synthesizer: LeanSynthesizer(
            fourState: true,
            eventDriven: true,
            plainLocals: true,
            parameterization: _parameters));
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_constant_map_initialization :
    let s : $t.State 1 1 1 1 := $t.init
    ($t.moore s).registerTransform = ($t.moore s).transformRegister := by
  decide
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('decide'));
    expect(result.output, isNot(contains('failed to synthesize')));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));

    final events = <Map<String, LogicValue>>[];
    var current = {
      'clk': LogicValue.zero,
      'reset': LogicValue.zero,
      'enable': LogicValue.one,
      'data': LogicValue.ofInt(0, 2),
      'resetValue': LogicValue.ofInt(0, 2)
    };
    void event(Map<String, LogicValue> change) {
      current = {...current, ...change};
      events.add(current);
    }

    event({});
    event({'reset': LogicValue.one});
    event({'clk': LogicValue.one});
    final aligned = events.length - 1;
    event({'clk': LogicValue.zero});
    event({'reset': LogicValue.zero});
    event({'clk': LogicValue.x});
    final rtl = systemVerilogFourState(dut, events);
    if (rtl == null) {
      markTestSkipped('Icarus Verilog (iverilog) not found.');
      return;
    }
    final rohd = await rohdEventTrace(dut, events);
    for (final trace in [rtl, rohd]) {
      expect(trace[aligned]['registerTransform'], LogicValue.ofInt(1, 2));
      expect(trace[aligned]['transformRegister'], LogicValue.ofInt(1, 2));
    }
    expect(rtl.last['registerTransform'], LogicValue.ofInt(1, 2));
    expect(rtl.last['transformRegister'], LogicValue.ofInt(1, 2));
    expect(rohd.last['registered'], LogicValue.filled(2, LogicValue.x));
    expect(rohd.last['registerTransform'], LogicValue.ofString('x1'));
    expect(rohd.last['transformRegister'], LogicValue.filled(2, LogicValue.x));
    for (final (j, input) in events.indexed) {
      model.addVector(input, rtl[j]);
    }
    await (LeanChecks()..add(model, model.vectorGuards())).run();
  });

  // Forgetting to transform a reset value can satisfy capture
  // tests but fails equivalence at the very first resetting edge.
  test('array register transport rejects untransformed reset payloads',
      () async {
    for (final mapped in [false, true]) {
      _Matrix matrix() => _Matrix([2, 3], ({name}) => _Entry(1, 1, name: name));
      final dut = _TransformRegister(
          Logic(), Logic(), Logic(), matrix(), matrix(),
          asynchronous: false,
          activeLow: false,
          wrongReset: true,
          mapped: mapped);
      final model = await leanModelOf(dut,
          synthesizer: LeanSynthesizer(
              fourState: true, eventDriven: true, plainLocals: true));
      final t = model.topName;
      final result = await (LeanChecks()..add(model, '''
theorem false_untransformed_reset :
    let i : $t.In :=
      ⟨LV.ofBV 1#1, LV.ofBV 1#1, LV.ofBV 0#1, LV.ofBV 0#12, LV.ofBV 4#12⟩
    ($t.moore ($t.stepIn $t.init i)).registerTransform =
      ($t.moore ($t.stepIn $t.init i)).transformRegister := by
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
}
