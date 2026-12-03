// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_array_permutation_test.dart
// Checked permutations over nested count-parametric heterogeneous payloads.
//
// 2026 December 3
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

const _n = LeanWidthExpr.parameter('N');
const _k = LeanWidthExpr.parameter('K');
const _w = LeanWidthExpr.parameter('W');
const _v = LeanWidthExpr.parameter('V');
const _index = LeanWidthExpr.parameter('index');
const _one = LeanWidthExpr.constant(1);
const _zero = LeanWidthExpr.constant(0);

class _Sample extends LogicStructure {
  final int w;
  Logic get data => elements[0];
  Logic get valid => elements[1];

  _Sample(this.w, {String? name})
      : super([Logic(name: 'data', width: w), Logic(name: 'valid')],
            name: name ?? 'sample');

  @override
  _Sample clone({String? name}) => _Sample(w, name: name);
}

typedef _Samples = TypedLogicArray<_Sample, LogicValue>;

class _Packet extends LogicStructure {
  final int k;
  final int w;
  final int v;
  Logic get tag => elements[0];
  _Samples get samples => elements[1] as _Samples;

  _Packet(this.k, this.w, this.v, {String? name})
      : super([
          Logic(name: 'tag', width: v),
          _Samples([k], ({name}) => _Sample(w, name: name), name: 'samples')
        ], name: name ?? 'packet');

  @override
  _Packet clone({String? name}) => _Packet(k, w, v, name: name);
}

typedef _Packets = TypedLogicArray<_Packet, LogicValue>;

class _Permute extends Module {
  final bool rotate;
  final bool badProof;

  _Permute(_Packets array,
      {this.rotate = false, bool badWiring = false, this.badProof = false})
      : super(
            definitionName: 'Permute_N${array.arrayElements.length}'
                '_K${array.arrayElements.first.k}'
                '_W${array.arrayElements.first.w}'
                '_V${array.arrayElements.first.v}'
                '_Rotate${rotate}_Bad${badWiring}_Proof$badProof') {
    array = addTypedInput('array', array);
    final permuted = addTypedOutput('permuted', array.clone);
    final restored = addTypedOutput('restored', array.clone);
    final n = array.arrayElements.length;
    for (var i = 0; i < n; i++) {
      final source = badWiring ? i : (rotate ? (i + 1) % n : n - 1 - i);
      permuted.arrayElements[i] <= array.arrayElements[source];
      final inverse = rotate ? (i + n - 1) % n : n - 1 - i;
      restored.arrayElements[i] <= permuted.arrayElements[inverse];
    }
  }
}

class _Harness extends Module {
  late final _Permute child;

  _Harness(_Packets array, {bool rotate = false})
      : super(definitionName: 'PermutationHarness_Rotate$rotate') {
    array = addTypedInput('array', array);
    child = _Permute(array, rotate: rotate);
    for (final port in child.outputs.entries) {
      final value = port.value as _Packets;
      addTypedOutput(port.key, value.clone) <= value;
    }
  }
}

class _Storage extends Module {
  final bool asynchronous;
  final List<FlipFlop<_Packets>> registers = [];
  _Storage? child;

  _Storage(_Packets data, _Packets resetValue,
      {required this.asynchronous,
      bool nested = false,
      List<Logic>? clocks,
      List<Logic>? resets,
      List<Logic>? enables})
      : super(
            definitionName: 'NestedStorage_N${data.arrayElements.length}'
                '_K${data.arrayElements.first.k}'
                '_W${data.arrayElements.first.w}'
                '_V${data.arrayElements.first.v}'
                '_A${asynchronous}_Nested$nested') {
    data = addTypedInput('data', data);
    resetValue = addTypedInput('resetValue', resetValue);
    clocks = [
      for (var bank = 0; bank < 2; bank++)
        addInput('clk$bank', clocks?[bank] ?? (Logic()..put(0)))
    ];
    resets = [
      for (var bank = 0; bank < 2; bank++)
        addInput(
            'reset$bank', resets?[bank] ?? (Logic()..put(bank == 0 ? 0 : 1)))
    ];
    enables = [
      for (var bank = 0; bank < 2; bank++)
        addInput('enable$bank', enables?[bank] ?? (Logic()..put(0)))
    ];
    if (nested) {
      child = _Storage(data, resetValue,
          asynchronous: asynchronous,
          clocks: clocks,
          resets: resets,
          enables: enables);
      for (var bank = 0; bank < 2; bank++) {
        addTypedOutput('q$bank', data.clone) <= child!.output('q$bank');
      }
    } else {
      for (var bank = 0; bank < 2; bank++) {
        final register = FlipFlop<_Packets>(clocks[bank], data,
            en: enables[bank],
            reset: bank == 0 ? resets[bank] : ~resets[bank],
            resetValue: resetValue,
            asyncReset: asynchronous);
        registers.add(register);
        addTypedOutput('q$bank', data.clone) <= register.q;
      }
    }
  }
}

class _ClockBank extends Module {
  final bool asynchronous;
  final bool activeLow;
  _ClockBank? child;

  _ClockBank(_Packets data, _Packets resetValue,
      {required this.asynchronous,
      required this.activeLow,
      bool nested = false,
      bool wrongClock = false,
      LogicArray? clocks,
      LogicArray? resets,
      LogicArray? enables})
      : super(
            definitionName: 'ClockBank_N${data.arrayElements.length}'
                '_K${data.arrayElements.first.k}'
                '_W${data.arrayElements.first.w}'
                '_V${data.arrayElements.first.v}'
                '_A${asynchronous}_L$activeLow'
                '_Nested${nested}_Bad$wrongClock') {
    data = addTypedInput('data', data);
    resetValue = addTypedInput('resetValue', resetValue);
    final n = data.arrayElements.length;
    clocks = addTypedInput('clocks', clocks ?? (LogicArray([n], 1)..put(0)));
    resets = addTypedInput(
        'resets',
        resets ??
            (LogicArray([n], 1)
              ..put(LogicValue.filled(
                  n, activeLow ? LogicValue.one : LogicValue.zero))));
    enables = addTypedInput('enables', enables ?? (LogicArray([n], 1)..put(0)));
    final q = addTypedOutput('q', data.clone);
    if (nested) {
      child = _ClockBank(data, resetValue,
          asynchronous: asynchronous,
          activeLow: activeLow,
          clocks: clocks,
          resets: resets,
          enables: enables);
      q <= child!.output('q');
    } else {
      for (var index = 0; index < n; index++) {
        final reset = resets.arrayElements[index];
        final register = FlipFlop<_Packet>(
            clocks.arrayElements[wrongClock ? 0 : index],
            data.arrayElements[index],
            en: enables.arrayElements[index],
            reset: activeLow ? ~reset : reset,
            resetValue: resetValue.arrayElements[index],
            asyncReset: asynchronous);
        q.arrayElements[index] <= register.q;
      }
    }
  }
}

LeanParameterization? _parameters(Module module) {
  if (module is! _Permute &&
      module is! _Harness &&
      module is! _Storage &&
      module is! _ClockBank &&
      module is! FlipFlop<_Packets>) {
    return null;
  }
  final arrays = [...module.inputs.values, ...module.outputs.values]
      .whereType<_Packets>()
      .toList();
  final array = arrays.first;
  final packet = array.arrayElements.first;
  final rotate = module is _Permute && module.rotate;
  final forward = rotate
      ? (_index + _one).lt(_n).choose(_index + _one, _zero)
      : _n - _one - _index;
  final backward =
      rotate ? _index.eq(_zero).choose(_n - _one, _index - _one) : forward;
  final proof = 'exact Spec.ArrayPermutation.'
      '${rotate ? 'rotate' : 'reverse'}_laws N';
  return LeanParameterization(values: {
    'N': array.arrayElements.length,
    'K': packet.k,
    'W': packet.w,
    'V': packet.v
  }, widths: {
    for (final array in arrays)
      for (final packet in array.arrayElements) ...{
        packet.tag: _v,
        for (final sample in packet.samples.arrayElements) sample.data: _w
      }
  }, arrayDimensions: {
    for (final array in arrays) ...{
      array: [_n],
      for (final packet in array.arrayElements) packet.samples: [_k]
    },
    if (module is _ClockBank)
      for (final name in ['clocks', 'resets', 'enables'])
        module.input(name) as LogicArray: [_n]
  }, arrayPermutations: {
    if (module is _Permute) ...{
      module.output('permuted') as _Packets: LeanArrayPermutation(
          source: array,
          forward: module.badProof
              ? _n.eq(const LeanWidthExpr.constant(3)).choose(forward, _zero)
              : forward,
          backward: backward,
          proof: module.badProof ? 'intro i hi; omega' : proof),
      module.output('restored') as _Packets: LeanArrayPermutation(
          source: module.output('permuted') as _Packets,
          forward: backward,
          backward: forward,
          proof: rotate
              ? 'intro i hi; have h := '
                  'Spec.ArrayPermutation.rotate_laws N i hi; exact '
                  '⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩'
              : proof)
    }
  }, arrayRegisterBanks: {
    if (module is _ClockBank && module.child == null)
      module.output('q') as _Packets: LeanArrayRegisterBank(
          data: module.input('data') as _Packets,
          clocks: module.input('clocks') as LogicArray,
          resets: module.input('resets') as LogicArray,
          enables: module.input('enables') as LogicArray,
          resetValues: module.input('resetValue') as _Packets,
          asyncReset: module.asynchronous,
          activeLow: module.activeLow)
  }, children: {
    if (module is _Harness) module.child: {'N': _n, 'K': _k, 'W': _w, 'V': _v},
    if (module is _Storage) ...{
      if (module.child != null)
        module.child!: {'N': _n, 'K': _k, 'W': _w, 'V': _v},
      for (final register in module.registers)
        register: {'N': _n, 'K': _k, 'W': _w, 'V': _v}
    },
    if (module is _ClockBank && module.child != null)
      module.child!: {'N': _n, 'K': _k, 'W': _w, 'V': _v}
  });
}

String _binding(LeanModel model,
    {required bool fourState, required bool rotate}) {
  final t = model.topName;
  final ty = fourState ? 'LV' : 'BitVec';
  final suffix = fourState ? 'Four' : '';
  final f = rotate
      ? '(fun i => if i + 1 < N then i + 1 else 0)'
      : '(fun i => N - 1 - i)';
  final b = rotate ? '(fun i => if i = 0 then N - 1 else i - 1)' : f;
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  return '''
def permutation (N : Nat) : Spec.ArrayPermutation N :=
  Spec.ArrayPermutation.ofNat N $f $b (Spec.ArrayPermutation.${rotate ? 'rotate' : 'reverse'}_laws N)
theorem ${t}_region {N K W V : Nat} :
    $t.Valid N K W V ↔ 0 < N ∧ 0 < K ∧ 0 < W ∧ 0 < V := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨hn, hk, hw, hv⟩
    have hs : 0 < K * (1 + W) := Nat.mul_pos hk (by omega)
    have ht : 0 < N * (K * (1 + W) + V) := Nat.mul_pos hn (by omega)
    simp only [$regions]
    omega
theorem ${t}_binding {N K W V : Nat}
    (array : $ty (N * (K * (1 + W) + V))) :
    ($t array).permuted = Spec.permuteFields$suffix (permutation N) array ∧
      ($t array).restored = array := by
  change Spec.permuteFields$suffix (permutation N) array =
      Spec.permuteFields$suffix (permutation N) array ∧
    Spec.permuteFields$suffix (permutation N).inverse
      (Spec.permuteFields$suffix (permutation N) array) = array
  exact ⟨rfl, Spec.permuteFields${suffix}_inverse _ array⟩
#kernel_checked ${t}_region
#kernel_checked ${t}_binding
${fourState ? '' : '''
theorem ${t}_typed {N K W V : Nat}
    (array : BitVec (N * (K * (1 + W) + V))) (i : Fin N) :
    (Spec.PackedLayout.array N
      (.pair (.bits V) (.array K (.pair (.bits W) (.bits 1))))).decode
        ($t array).permuted i =
    (Spec.PackedLayout.array N
      (.pair (.bits V) (.array K (.pair (.bits W) (.bits 1))))).decode
        array ((permutation N).forward i) := by
  rw [(${t}_binding array).1]
  exact Spec.permuteFields_typed _ _ _ _
#kernel_checked ${t}_typed
'''}
#kernel_checked Spec.permuteFields_typed
#kernel_checked Spec.permuteFieldsFour_at
#kernel_checked Spec.permuteFieldsFour_inverse
#kernel_checked Spec.permuteFieldsFour_allX
''';
}

_Packets _packets(int n, int k, int w, int v) =>
    _Packets([n], ({name}) => _Packet(k, w, v, name: name));

String _storageBinding(LeanModel model) {
  final t = model.topName;
  final top = model.top as _Storage;
  final dut = top.child ?? top;
  final spec = dut.asynchronous ? 'Spec.FourAsync' : 'Spec.FourEvent';
  final unfold = model.unfoldNames
      .where((name) => !name.startsWith('Rohd.LV.'))
      .join(', ');
  var path = '';
  if (top.child != null) {
    path = '${model.topDefinition.result.modelStateElements.entries.singleWhere(
          (e) => identical(e.value, dut),
        ).key}.';
  }
  final definition =
      model.definitions.singleWhere((d) => identical(d.result.module, dut));
  final buf = StringBuffer();
  for (final (bank, register) in dut.registers.indexed) {
    final field = definition.result.modelStateElements.entries
        .singleWhere((e) => identical(e.value, register))
        .key;
    final stateDefinition = model.definitions
        .singleWhere((d) => d.name == model.definitionNameOf(register));
    final representative = stateDefinition.result.module as FlipFlop<_Packets>;
    final payload = stateDefinition.result.modelStateElements.entries
        .singleWhere((e) => identical(e.value, representative.q))
        .key;
    final state = '$path$field.';
    final reset = bank == 0 ? 'i.reset0' : '(LV.not i.reset1)';
    buf.writeln('''
def bank${bank}Input {N K W V : Nat} (i : $t.In N K W V) :
    $spec.Input (N * (K * (1 + W) + V)) :=
  ⟨i.clk$bank, ⟨i.data, i.enable$bank, $reset, i.resetValue⟩⟩
def bank${bank}State {N K W V : Nat} (s : $t.State N K W V) :
    $spec.State (N * (K * (1 + W) + V)) :=
  ⟨s.${state}previous_clk, ${dut.asynchronous ? 's.${state}previous_reset, ' : ''}s.$state$payload⟩
theorem bank${bank}_event {N K W V : Nat} (s : $t.State N K W V)
    (i : $t.In N K W V) :
    bank${bank}State ($t.stepIn s i) =
      $spec.rtlNext true (bank${bank}State s) (bank${bank}Input i) := by
  simp [bank${bank}State, bank${bank}Input, $t.stepIn, $t.cycleIn,
    $unfold, $spec.rtlNext, ${dut.asynchronous ? '$spec.triggered, ' : ''}
    Spec.FourRegister.rtlNext, Spec.FourRegister.tree, Spec.IfTree.rtl]
theorem bank${bank}_run {N K W V : Nat} (s : $t.State N K W V)
    (events : List ($t.In N K W V)) :
    bank${bank}State ($t.runState s events) =
      events.foldl (fun state i => $spec.rtlNext true state (bank${bank}Input i))
        (bank${bank}State s) :=
  Spec.runState_refines _ _ _ bank${bank}_event s events
#kernel_checked bank${bank}_event
#kernel_checked bank${bank}_run
''');
  }
  return buf.toString();
}

String _clockBankBinding(LeanModel model) {
  final t = model.topName;
  final top = model.top as _ClockBank;
  final dut = top.child ?? top;
  var path = '';
  if (top.child != null) {
    path = '${model.topDefinition.result.modelStateElements.entries.singleWhere(
          (e) => identical(e.value, dut),
        ).key}.';
  }
  final definition =
      model.definitions.singleWhere((d) => identical(d.result.module, dut));
  String field(Logic signal) =>
      '$path${definition.result.modelStateElements.entries.singleWhere(
            (e) => identical(e.value, signal),
          ).key}';
  final data = field(dut.output('q'));
  final clocks = field(dut.input('clocks'));
  final resets = field(dut.input('resets'));
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final a = dut.asynchronous;
  final l = dut.activeLow;
  return '''
theorem ${t}_region {N K W V : Nat} :
    $t.Valid N K W V ↔ 0 < N ∧ 0 < K ∧ 0 < W ∧ 0 < V := by
  constructor
  · intro h
    simp only [$regions] at h
    omega
  · rintro ⟨hn, hk, hw, hv⟩
    have hs : 0 < K * (1 + W) := Nat.mul_pos hk (by omega)
    have ht : 0 < N * (K * (1 + W) + V) := Nat.mul_pos hn (by omega)
    simp only [$regions]
    omega
def bankInput {N K W V : Nat} (i : $t.In N K W V) :
    Spec.ArrayEventBank.Input N (K * (1 + W) + V) :=
  ⟨LV.cast (by simp) i.clocks, LV.cast (by simp) i.resets,
    LV.cast (by simp) i.enables, i.data, i.resetValue⟩
def bankState {N K W V : Nat} (s : $t.State N K W V) :
    Spec.ArrayEventBank.State N (K * (1 + W) + V) :=
  ⟨s.$clocks, s.$resets, s.$data⟩
theorem bank_event {N K W V : Nat} (s : $t.State N K W V)
    (i : $t.In N K W V) :
    bankState ($t.stepIn s i) =
      Spec.ArrayEventBank.next $a $l (bankState s) (bankInput i) := by
  rfl
theorem bank_run {N K W V : Nat} (s : $t.State N K W V)
    (events : List ($t.In N K W V)) :
    bankState ($t.runState s events) =
      events.foldl (fun state input => Spec.ArrayEventBank.next $a $l state (bankInput input))
        (bankState s) :=
  Spec.runState_refines _ _ _ bank_event s events
theorem bank_element_event {N K W V : Nat} (s : $t.State N K W V)
    (i : $t.In N K W V) (index : Fin N) :
    Spec.ArrayEventBank.stateAt (bankState ($t.stepIn s i)) index =
      Spec.ArrayEventBank.elementNext $a (Spec.ArrayEventBank.stateAt (bankState s) index)
        (Spec.ArrayEventBank.inputAt $l (bankInput i) index) := by
  rw [bank_event, Spec.ArrayEventBank.next_at]
theorem bank_initial {N K W V : Nat} :
    bankState ($t.init (N := N) (K := K) (W := W) (V := V)) =
      Spec.ArrayEventBank.State.mk (LV.ofBV 0#N) (LV.ofBV 0#N)
        (LV.allX (N * (K * (1 + W) + V))) := by
  rfl
theorem bank_output {N K W V : Nat} (s : $t.State N K W V) :
    ($t.moore s).q = (bankState s).data := by
  rfl
#kernel_checked ${t}_region
#kernel_checked bank_event
#kernel_checked bank_run
#kernel_checked bank_element_event
#kernel_checked bank_initial
#kernel_checked bank_output
#kernel_checked Spec.ArrayEventBank.run_at
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Both independent array counts and heterogeneous widths remain symbolic;
  // root and parent-owned boundaries exercise the nested codecs.
  test('symbolic permutations bind nested heterogeneous count families',
      () async {
    final checks = LeanChecks();
    for (final fourState in [false, true]) {
      for (final nested in [false, true]) {
        for (final rotate in [false, true]) {
          final array = _packets(3, 2, 8, 3);
          final model = await leanModelOf(
              nested
                  ? _Harness(array, rotate: rotate)
                  : _Permute(array, rotate: rotate),
              synthesizer: LeanSynthesizer(
                  fourState: fourState, parameterization: _parameters));
          checks.add(
              model, _binding(model, fourState: fourState, rotate: rotate),
              imports: const ['Rohd.Spec.ArrayPermutation']);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // Every leaf, including invalid rails in inner arrays, is compared raw.
  test('symbolic permutations replay singleton odd wide and nested raw rails',
      () async {
    final checks = LeanChecks();
    for (final (n, k, w, v) in [(1, 1, 1, 1), (3, 2, 8, 3), (4, 3, 65, 7)]) {
      for (final rotate in [false, true]) {
        final array = _packets(n, k, w, v);
        final dut = _Harness(array, rotate: rotate);
        final model = await leanModelOf(dut,
            synthesizer: LeanSynthesizer(
                fourState: true, parameterization: _parameters));
        final values = [
          for (var seed = 0; seed < 4; seed++)
            [
              for (var i = 0; i < n; i++)
                LogicValue.ofIterable([
                  for (var bit = 0; bit < array.elementWidth; bit++)
                    [
                      LogicValue.zero,
                      LogicValue.one,
                      LogicValue.x,
                      LogicValue.z
                    ][(seed + i + bit) % 4]
                ])
            ]
        ];
        final events = [
          for (final row in values) {'array': row.rconcat()}
        ];
        final expected = [
          for (final row in values)
            {
              'permuted': [
                for (var i = 0; i < n; i++)
                  row[rotate ? (i + 1) % n : n - 1 - i]
              ].rconcat(),
              'restored': row.rconcat()
            }
        ];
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

  // A seed-sized wire match cannot establish an inverse at every N.
  test('symbolic permutation rejects wrong wiring and false universal laws',
      () async {
    await expectLater(
        leanModelOf(_Permute(_packets(3, 2, 8, 3), badWiring: true),
            synthesizer: LeanSynthesizer(parameterization: _parameters)),
        throwsA(isA<LeanSynthesisException>()));
    await Simulator.reset();
    final model = await leanModelOf(
        _Permute(_packets(3, 2, 8, 3), badProof: true),
        synthesizer: LeanSynthesizer(parameterization: _parameters));
    final result = await (LeanChecks()..add(model, '')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('omega'));
  });

  // An input annotation is unused; a duplicate source is not a permutation.
  test('permutation schemas reject unused duplicate and conflicting claims',
      () async {
    for (final failure in ['unused', 'duplicate', 'conflict']) {
      final dut = _Permute(_packets(3, 2, 8, 3));
      LeanParameterization? parameters(Module module) {
        final base = _parameters(module);
        if (!identical(module, dut)) {
          return base;
        }
        final input = dut.input('array') as _Packets;
        final output = dut.output('permuted') as _Packets;
        return LeanParameterization(
            values: base!.values,
            widths: base.widths,
            arrayDimensions: base.arrayDimensions,
            arrayTransposes: {
              if (failure == 'conflict') output: input
            },
            arrayPermutations: {
              ...base.arrayPermutations,
              if (failure == 'duplicate')
                output: LeanArrayPermutation(
                    source: input,
                    forward: _zero,
                    backward: _zero,
                    proof: 'intro i hi; omega'),
              if (failure == 'unused')
                input: LeanArrayPermutation(
                    source: output,
                    forward: _index,
                    backward: _index,
                    proof: 'intro i hi; simp [hi]')
            });
      }

      await expectLater(
          leanModelOf(dut,
              synthesizer: LeanSynthesizer(parameterization: parameters)),
          throwsA(isA<LeanSynthesisException>()),
          reason: failure);
      await Simulator.reset();
    }
  });

  // Storage is whole-array, not one proof/state field per seed element.
  // Both counts and both payload widths quantify over arbitrary histories.
  test(
      'nested count-parametric storage binds independent reset clock histories',
      () async {
    final checks = LeanChecks();
    for (final asynchronous in [false, true]) {
      for (final nested in [false, true]) {
        final model = await leanModelOf(
            _Storage(_packets(3, 2, 8, 3), _packets(3, 2, 8, 3),
                asynchronous: asynchronous, nested: nested),
            synthesizer: LeanSynthesizer(
                fourState: true,
                eventDriven: true,
                parameterization: _parameters));
        checks.add(model, _storageBinding(model),
            imports: const ['Rohd.Spec.FourStateRegions']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // The number of independent clocks, resets and state elements varies with N.
  // Every configured register is checked before lifting arbitrary events.
  test('count-parametric clock banks bind nested arbitrary histories',
      () async {
    final checks = LeanChecks();
    for (final asynchronous in [false, true]) {
      for (final activeLow in [false, true]) {
        for (final nested in [false, true]) {
          final model = await leanModelOf(
              _ClockBank(_packets(3, 2, 8, 3), _packets(3, 2, 8, 3),
                  asynchronous: asynchronous,
                  activeLow: activeLow,
                  nested: nested),
              synthesizer: LeanSynthesizer(
                  fourState: true,
                  eventDriven: true,
                  parameterization: _parameters));
          checks.add(model, _clockBankBinding(model),
              imports: const ['Rohd.Spec.ArrayEventBank']);
          await Simulator.reset();
        }
      }
    }
    await checks.run();
  });

  // Replay actual RTL and ROHD separately, including their different initial
  // rails and invalid-control execution rules. No output is repaired or masked.
  test('count-parametric clock banks replay independent domains and raw XZ',
      () async {
    final checks = LeanChecks();
    var disagreements = 0;
    for (final (n, k, w, v) in [(1, 1, 1, 1), (3, 2, 8, 3), (4, 3, 65, 7)]) {
      for (final asynchronous in [false, true]) {
        for (final activeLow in [false, true]) {
          final array = _packets(n, k, w, v);
          final width = array.width;
          final elementWidth = array.elementWidth;
          final dut = _ClockBank(array, _packets(n, k, w, v),
              asynchronous: asynchronous, activeLow: activeLow, nested: true);
          final model = await leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  fourState: true,
                  eventDriven: true,
                  parameterization: _parameters));
          final zero = LogicValue.ofInt(0, width);
          final controlsZero = LogicValue.ofInt(0, n);
          final controlsOne = LogicValue.filled(n, LogicValue.one);
          final inactive = activeLow ? controlsOne : controlsZero;
          final asserted = activeLow ? controlsZero : controlsOne;
          final payload = LogicValue.ofIterable([
            for (var bit = 0; bit < width; bit++)
              [
                LogicValue.zero,
                LogicValue.one,
                LogicValue.x,
                LogicValue.z
              ][bit % 4]
          ]);
          final events = <Map<String, LogicValue>>[];
          var current = {
            'clocks': controlsZero,
            'resets': inactive,
            'enables': controlsZero,
            'data': zero,
            'resetValue': payload
          };
          void event(Map<String, LogicValue> change) {
            current = {...current, ...change};
            events.add(current);
          }

          event({});
          event({'resets': asserted});
          event({'clocks': controlsOne});
          final recovered = events.length - 1;
          event({'clocks': controlsZero});
          event({'resetValue': zero});
          final heldReset = events.length - 1;
          event({'resets': inactive});
          for (var index = 0; index < n; index++) {
            final mask = LogicValue.ofBigInt(BigInt.one << index, n);
            event({'enables': mask, 'data': ~payload});
            event({'clocks': mask});
            event({'clocks': controlsZero});
          }
          final beforeInvalid = events.length;
          final invalid = [
            LogicValue.x,
            for (var index = 1; index < n; index++) LogicValue.zero
          ].rconcat();
          event({'enables': invalid});
          event({'clocks': controlsOne});
          event({'clocks': controlsZero});
          event({'resets': invalid});
          event({'data': payload});
          event({'clocks': invalid});
          event({'data': zero});
          event({
            'clocks': [
              LogicValue.z,
              for (var index = 1; index < n; index++) LogicValue.zero
            ].rconcat()
          });
          event({'clocks': controlsZero, 'resets': inactive});
          event({'resets': asserted});
          event({'clocks': controlsOne});
          event({'clocks': controlsZero});
          final rtl = systemVerilogFourState(dut, events);
          if (rtl == null) {
            markTestSkipped('Icarus Verilog (iverilog) not found.');
            return;
          }
          final rohd = await rohdEventTrace(dut, events);
          expect(rtl[heldReset]['q'], payload);
          expect(rohd[heldReset]['q'], payload);
          for (var j = recovered; j < beforeInvalid; j++) {
            expect(rohd[j], rtl[j], reason: 'known-control event $j, N=$n');
          }
          expect(rtl.last['q'], zero);
          expect(rohd.last['q'], zero);
          String literal(LogicValue bits) =>
              LeanSynthesizer.fourStateLiteral(bits);
          var prior = LogicValue.filled(width, LogicValue.z);
          var previousClocks = controlsZero;
          var previousResets = controlsZero;
          final guards = StringBuffer();
          for (final (j, input) in events.indexed) {
            model.addVector(input, rtl[j]);
            if (rtl[j]['q'] != rohd[j]['q']) {
              disagreements++;
            }
            final reset = activeLow ? ~input['resets']! : input['resets']!;
            final terms = <String>[];
            final expected = <String>[];
            final spec = asynchronous ? 'Spec.FourAsync' : 'Spec.FourEvent';
            for (var index = 0; index < n; index++) {
              LogicValue bit(LogicValue bits) =>
                  bits.getRange(index, index + 1);
              LogicValue element(LogicValue bits) => bits.getRange(
                  index * elementWidth, (index + 1) * elementWidth);
              terms.add('($spec.rohdNext true'
                  ' ⟨${literal(bit(previousClocks))},'
                  ' ${asynchronous ? '${literal(bit(previousResets))}, ' : ''}'
                  ' ${literal(element(prior))}⟩'
                  ' ⟨${literal(bit(input['clocks']!))},'
                  ' ⟨${literal(element(input['data']!))},'
                  ' ${literal(bit(input['enables']!))},'
                  ' ${literal(bit(reset))},'
                  ' ${literal(element(input['resetValue']!))}⟩⟩).value');
              expected.add(literal(element(rohd[j]['q']!)));
            }
            guards.writeln('#guard [${terms.join(', ')}] ='
                ' [${expected.join(', ')}]');
            prior = rohd[j]['q']!;
            previousClocks = input['clocks']!;
            previousResets = reset;
          }
          checks.add(model, '${model.vectorGuards()}\n$guards',
              imports: const ['Rohd.Spec.FourStateRegions']);
          await Simulator.reset();
        }
      }
    }
    expect(disagreements, greaterThan(0));
    await checks.run();
  });

  // Cross-axis seed coincidences must not authorize cross-wired clock domains
  // or a reset mode/value that differs from the actual child flop.
  test('clock bank schemas reject wrong domains modes and reset values',
      () async {
    for (final failure in [
      'clock',
      'mode',
      'reset',
      'twoState',
      'sampled',
      'cardinality'
    ]) {
      final dut = _ClockBank(_packets(2, 2, 8, 3), _packets(2, 2, 8, 3),
          asynchronous: true, activeLow: false, wrongClock: failure == 'clock');
      LeanParameterization? parameters(Module module) {
        final base = _parameters(module);
        if (!identical(module, dut)) {
          return base;
        }
        return LeanParameterization(
            values: base!.values,
            widths: base.widths,
            arrayDimensions: {
              ...base.arrayDimensions,
              if (failure == 'cardinality')
                dut.input('clocks') as LogicArray: [_k]
            },
            arrayRegisterBanks: {
              dut.output('q') as _Packets: LeanArrayRegisterBank(
                  data: dut.input('data') as _Packets,
                  resetValues:
                      dut.input(failure == 'reset' ? 'data' : 'resetValue')
                          as _Packets,
                  clocks: dut.input('clocks') as LogicArray,
                  enables: dut.input('enables') as LogicArray,
                  resets: dut.input('resets') as LogicArray,
                  asyncReset: failure != 'mode')
            });
      }

      await expectLater(
          leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  fourState: failure != 'twoState',
                  eventDriven: failure != 'sampled',
                  parameterization: parameters)),
          throwsA(isA<LeanSynthesisException>()),
          reason: failure);
      await Simulator.reset();
    }
  });
}
