// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_four_state_regions_test.dart
// Dependent-width dual-rail bindings and exceptional operation regions.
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
const _i = LeanWidthExpr.parameter('I');
const _k = LeanWidthExpr.parameter('K');
const _l = LeanWidthExpr.parameter('L');
const _n = LeanWidthExpr.parameter('N');

class _FourRegions extends Module {
  final int offset;
  final int length;
  final int count;
  late final BusSubset window;
  late final BusSubset reversed;
  late final ReplicationOp repeated;

  _FourRegions(Logic a, Logic b, Logic index, Logic padding, this.offset,
      this.length, this.count)
      : super(definitionName: 'FourRegions') {
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    index = addInput('index', index, width: index.width);
    padding = addInput('padding', padding, width: padding.width);
    addOutput('quotient', width: a.width) <= a / b;
    addOutput('remainder', width: a.width) <= a % b;
    addOutput('selected') <= a[index];
    addOutput('sum', width: a.width) <= a + b;
    addOutput('product', width: a.width) <= a * b;
    addOutput('joined', width: a.width + padding.width) <=
        [a, padding].concat();
    window = BusSubset(a, offset, offset + length - 1);
    reversed = BusSubset(a, offset + length - 1, offset);
    repeated = ReplicationOp(window.subset, count);
    addOutput('sliced', width: length) <= window.subset;
    addOutput('backward', width: length) <= reversed.subset;
    addOutput('tiled', width: length * count) <= repeated.replicated;
    addOutput('fixed', width: a.width * 2) <= ReplicationOp(a, 2).replicated;
    addOutput('unknown', width: a.width) <=
        Const(LogicValue.filled(a.width, LogicValue.x));
    addOutput('floating', width: a.width) <=
        Const(LogicValue.filled(a.width, LogicValue.z));
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('a').width,
        'V': input('padding').width,
        'I': input('index').width,
        'K': length,
        'L': offset,
        'N': count
      }, widths: {
        input('a'): _w,
        input('b'): _w,
        input('index'): _i,
        input('padding'): _v,
        output('joined'): _v + _w,
        output('unknown'): _w,
        output('floating'): _w,
      }, slices: {
        window: const LeanSlice(start: _l, length: _k),
        reversed: const LeanSlice(start: _l, length: _k, reversed: true)
      }, replications: {
        repeated: _n
      }, widthEqualityProof: 'omega');
}

class _FourHarness extends Module {
  late final _FourRegions child;

  _FourHarness(int w, int v, int i, int k, int l, int n)
      : super(definitionName: 'FourRegionsHarness') {
    final a = addInput('a', Logic(width: w), width: w);
    final b = addInput('b', Logic(width: w), width: w);
    final index = addInput('index', Logic(width: i), width: i);
    final padding = addInput('padding', Logic(width: v), width: v);
    child = _FourRegions(a, b, index, padding, l, k, n);
    for (final port in child.outputs.entries) {
      addOutput(port.key, width: port.value.width) <= port.value;
    }
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('a').width,
        'V': input('padding').width,
        'I': input('index').width,
        'K': child.length,
        'L': child.offset,
        'N': child.count
      }, widths: {
        input('a'): _w,
        input('b'): _w,
        input('index'): _i,
        input('padding'): _v
      }, children: {
        child: {'W': _w, 'V': _v, 'I': _i, 'K': _k, 'L': _l, 'N': _n}
      }, widthEqualityProof: 'omega');
}

class _FourRecord extends LogicStructure {
  final int dataWidth;
  final int tagWidth;
  Logic get data => elements[0];
  Logic get tag => elements[1];

  _FourRecord(this.dataWidth, this.tagWidth, {String? name})
      : super([
          Logic(name: 'data', width: dataWidth),
          Logic(name: 'tag', width: tagWidth)
        ], name: name ?? 'record');

  @override
  _FourRecord clone({String? name}) =>
      _FourRecord(dataWidth, tagWidth, name: name ?? this.name);
}

class _FourFields extends Module {
  late final _FourRecord _record;
  late final _FourFields? child;

  _FourFields(_FourRecord record, {bool nested = false})
      : super(definitionName: nested ? 'FourFieldsHarness' : 'FourFields') {
    _record = record = addTypedInput('record', record);
    final result = addTypedOutput('result', record.clone);
    if (nested) {
      child = _FourFields(record);
      result <= child!.output('result');
    } else {
      child = null;
      result.data <= ~record.data;
      result.tag <= record.tag;
    }
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': _record.dataWidth,
        'V': _record.tagWidth
      }, widths: {
        _record.data: _w,
        _record.tag: _v
      }, children: {
        if (child != null) child!: {'W': _w, 'V': _v}
      });
}

class _FourChoices extends Module {
  late final _FourChoices? child;

  _FourChoices(Logic select, Logic a, Logic b, {bool nested = false})
      : super(definitionName: nested ? 'FourChoicesHarness' : 'FourChoices') {
    select = addInput('select', select);
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    if (nested) {
      child = _FourChoices(select, a, b);
      for (final port in child!.outputs.entries) {
        addOutput(port.key, width: port.value.width) <= port.value;
      }
    } else {
      child = null;
      addOutput('chosen', width: a.width) <= mux(select, a, b);
      addOutput('equal') <= a.eq(b);
      addOutput('unequal') <= a.neq(b);
      addOutput('less') <= a.lt(b);
      addOutput('atMost') <= a.lte(b);
      addOutput('greater') <= a.gt(b);
      addOutput('atLeast') <= a.gte(b);
    }
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('a').width
      }, widths: {
        input('a'): _w,
        input('b'): _w
      }, children: {
        if (child != null) child!: {'W': _w}
      });
}

LeanSynthesizer _synthesizer() => LeanSynthesizer(
    fourState: true,
    parameterization: (m) => switch (m) {
          _FourRegions() => m.parameters(),
          _FourHarness() => m.parameters(),
          _FourFields() => m.parameters(),
          _FourChoices() => m.parameters(),
          _ => null
        });

String _binding(LeanModel model) {
  final t = model.topName;
  final definitions = model.unfoldNames.join(', ');
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final app = '$t h a b index padding';
  return '''
theorem ${t}_region {W V I K L N : Nat} :
    $t.Valid W V I K L N ↔
      0 < W ∧ 0 < V ∧ 0 < I ∧ 0 < K ∧ L + K ≤ W ∧ 0 < N := by
  simp only [$regions]
  constructor
  · omega
  · rintro ⟨hw, hv, hi, hk, hl, hn⟩
    have hp := Nat.mul_pos hk hn
    omega

theorem ${t}_binding {W V I K L N : Nat} (h : $t.Valid W V I K L N)
    (a b : LV W) (index : LV I) (padding : LV V) :
    ($app).quotient = Spec.lvDiv a b ∧
    ($app).remainder = Spec.lvMod a b ∧
    ($app).selected = LV.index a index ∧
    ($app).sum = LV.guard (a.known && b.known) (a.val + b.val) ∧
    ($app).product = LV.guard (a.known && b.known) (a.val * b.val) ∧
    ($app).joined = LV.cast (by omega : W + V = V + W) (LV.append a padding) ∧
    ($app).sliced = LV.extract L K a ∧
    ($app).backward = LV.reverse (LV.extract L K a) ∧
    ($app).tiled = LV.replicate N (LV.extract L K a) ∧
    ($app).fixed = LV.replicate 2 a ∧
    ($app).unknown = LV.allX W ∧
    ($app).floating = ⟨BitVec.allOnes W, BitVec.allOnes W⟩ := by
  simp [$definitions, Spec.lvDiv, Spec.lvMod] <;> rfl

theorem ${t}_defined {W V I K L N : Nat} (h : $t.Valid W V I K L N)
    (a b : LV W) (index : LV I) (padding : LV V) :
    ((($app).quotient).known = true ↔ Spec.DivDefined a b) ∧
    ((($app).remainder).known = true ↔ Spec.DivDefined a b) ∧
    ((($app).selected).known = true ↔ Spec.IndexDefined a index) ∧
    ((($app).sum).known = true ↔ a.known = true ∧ b.known = true) ∧
    ((($app).product).known = true ↔ a.known = true ∧ b.known = true) := by
  have hw : 0 < W := (${t}_region.mp h).1
  simp only [(${t}_binding h a b index padding).1,
    (${t}_binding h a b index padding).2.1,
    (${t}_binding h a b index padding).2.2.1,
    (${t}_binding h a b index padding).2.2.2.1,
    (${t}_binding h a b index padding).2.2.2.2.1]
  simp [Spec.div_defined_iff hw, Spec.mod_defined_iff hw, Spec.index_defined_iff,
    Spec.guard_defined_iff hw]

theorem ${t}_exceptional {W V I K L N : Nat} (h : $t.Valid W V I K L N)
    (a b : LV W) (index : LV I) (padding : LV V)
    (hd : Spec.DivZero a b ∨ Spec.DivUnknown a b)
    (hi : index.known = false ∨ W ≤ index.val.toNat) :
    ($app).quotient = LV.allX W ∧ ($app).remainder = LV.allX W ∧
    ($app).selected = LV.allX 1 := by
  have hd := Spec.div_exceptional a b hd
  have hi := Spec.index_exceptional a index hi
  simpa only [(${t}_binding h a b index padding).1,
    (${t}_binding h a b index padding).2.1,
    (${t}_binding h a b index padding).2.2.1] using And.intro hd.1 (And.intro hd.2 hi)

#kernel_checked ${t}_region
#kernel_checked ${t}_binding
#kernel_checked ${t}_defined
#kernel_checked ${t}_exceptional
#kernel_checked Spec.div_regions_cover
#kernel_checked Spec.div_regions_disjoint
#kernel_checked Spec.div_normal
#kernel_checked Spec.index_regions_cover
#kernel_checked Spec.index_in_range
#kernel_checked Spec.all_known_indices_defined_iff
#kernel_checked Spec.exists_out_of_range_iff
''';
}

String _choiceBinding(LeanModel model) {
  final t = model.topName;
  final app = '$t select a b';
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  return '''
theorem ${t}_region {W : Nat} : $t.Valid W ↔ 0 < W := by
  simp only [$regions]
  omega

theorem ${t}_binding {W : Nat} (select : LV 1) (a b : LV W) :
    ($app).chosen = LV.mux select a b ∧
    ($app).equal = LV.eq a b ∧
    ($app).unequal = LV.ne a b ∧
    ($app).less = Spec.lvRelation BitVec.ult a b ∧
    ($app).atMost = Spec.lvRelation BitVec.ule a b ∧
    ($app).greater = Spec.lvRelation (fun x y => BitVec.ult y x) a b ∧
    ($app).atLeast = Spec.lvRelation (fun x y => BitVec.ule y x) a b := by
  simp [${model.unfoldNames.join(', ')}, Spec.lvRelation]

theorem ${t}_defined {W : Nat} (select : LV 1) (a b : LV W) :
    ((($app).chosen).known = true ↔ Spec.MuxDefined select a b) ∧
    ((($app).equal).known = true ↔ Spec.EqDefined a b) ∧
    ((($app).unequal).known = true ↔ Spec.EqDefined a b) ∧
    ((($app).less).known = true ↔ Spec.CompareKnown a b) ∧
    ((($app).atMost).known = true ↔ Spec.CompareKnown a b) ∧
    ((($app).greater).known = true ↔ Spec.CompareKnown a b) ∧
    ((($app).atLeast).known = true ↔ Spec.CompareKnown a b) := by
  rcases ${t}_binding select a b with ⟨hm, he, hn, hl, hle, hg, hge⟩
  simp only [hm, he, hn, hl, hle, hg, hge, Spec.mux_defined_iff,
    Spec.eq_defined_iff, Spec.ne_defined_iff, Spec.relation_defined_iff, and_self]

theorem ${t}_backend_regions {W : Nat} (select : LV 1) (a b : LV W) :
    (($app).chosen = Spec.lvMuxPreserveZ select a b ↔
      select.known = true ∨ Spec.sharedZMask a b = 0#W) ∧
    (($app).equal = Spec.lvEqRohd a b ↔
      Spec.CompareKnown a b ∨ Spec.knownMismatch a b = 0#W) ∧
    (($app).unequal = Spec.lvNeRohd a b ↔
      Spec.CompareKnown a b ∨ Spec.knownMismatch a b = 0#W) := by
  rcases ${t}_binding select a b with ⟨hm, he, hn, _⟩
  simp only [hm, he, hn, Spec.mux_preserveZ_agrees_iff,
    Spec.eq_rohd_agrees_iff, Spec.ne_rohd_agrees_iff, and_self]

#kernel_checked ${t}_region
#kernel_checked ${t}_binding
#kernel_checked ${t}_defined
#kernel_checked ${t}_backend_regions
#kernel_checked Spec.mux_unknown_inv
#kernel_checked Spec.mux_unknown_bit_defined_iff
#kernel_checked Spec.mux_same_known
#kernel_checked Spec.mux_preserveZ_defined_iff
#kernel_checked Spec.mux_preserveZ_difference
#kernel_checked Spec.eq_regions
#kernel_checked Spec.eq_mismatch
#kernel_checked Spec.eq_equal
#kernel_checked Spec.eq_unknown
#kernel_checked Spec.relation_normal
#kernel_checked Spec.relation_unknown
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Each topology is checked for all legal widths and values; replay below
  // supplements, rather than substitutes for, the symbolic bindings.
  test('dependent four-state regions bind arithmetic indexing and wiring',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final harness = _FourHarness(8, 3, 4, 3, 5, 2);
      final dut = nested ? harness : harness.child;
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      checks.add(model, _binding(model),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Include zero divisors, unknown operands/indices, both sides of the
  // index boundary, a selected Z and a known bit in a partly unknown payload.
  test('exceptional four-state regions replay X and Z without filtering',
      () async {
    final checks = LeanChecks();
    for (final (w, v, i, k, l, n) in [
      (1, 2, 1, 1, 0, 1),
      (8, 3, 3, 3, 5, 2),
      (8, 3, 4, 3, 5, 2),
      (65, 7, 7, 9, 56, 3)
    ]) {
      final dut = _FourHarness(w, v, i, k, l, n);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      LogicValue known(int x, int width) => LogicValue.ofInt(x, width);
      final x = LogicValue.filled(w, LogicValue.x);
      final z = LogicValue.filled(w, LogicValue.z);
      final partial = LogicValue.ofIterable([
        LogicValue.one,
        for (var bit = 1; bit < w; bit++)
          if (bit.isEven) LogicValue.x else LogicValue.z
      ]);
      final cases = [
        (known(1, w), known(1, w), known(0, i)),
        (known(1, w), known(0, w), known(w - 1, i)),
        if (w < (1 << i)) (known(0, w), known(0, w), known(w, i)),
        (x, known(1, w), known(0, i)),
        (known(0, w), z, known(0, i)),
        (z, known(1, w), known(w - 1, i)),
        (partial, known(1, w), known(0, i)),
        (partial, known(1, w), known(w - 1, i)),
        (known(0, w), known(1, w), LogicValue.filled(i, LogicValue.x)),
        (known(0, w), known(1, w), LogicValue.filled(i, LogicValue.z)),
      ];
      final stimulus = [
        for (final (a, b, index) in cases)
          {
            'a': a,
            'b': b,
            'index': index,
            'padding': LogicValue.filled(v, LogicValue.z)
          }
      ];
      final guards = leanFourStateGuards(model, stimulus);
      if (guards == null) {
        return;
      }
      for (final (j, inputs) in stimulus.indexed) {
        inputs.forEach(
            (name, value) => dut.input(name).srcConnection!.put(value));
        expect({for (final o in dut.outputs.entries) o.key: o.value.value},
            model.vectors[j].outputs,
            reason: 'W=$w case $j must compare every X/Z output.');
      }
      checks.add(model, '$guards\n${_binding(model)}',
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Known operands do not suffice: division by zero remains undefined.
  test('a false normal-region claim is rejected', () async {
    final model = await leanModelOf(_FourHarness(8, 3, 4, 3, 5, 2),
        synthesizer: _synthesizer());
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_defined (h : $t.Valid 8 3 4 3 5 2) :
    (($t h (LV.ofBV 1#8) (LV.ofBV 0#8) (LV.ofBV 0#4)
      (LV.ofBV 0#3)).quotient).known = true := by
  simp [${model.unfoldNames.join(', ')}, LV.guard, LV.known, LV.allX]
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('unsolved goals'));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });

  // Packed field extraction must retain the invalid rail through each
  // hierarchy level; NOT converts only the data-field Z bits to X.
  test('dependent structured fields preserve four-state rails', () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final record = _FourRecord(65, 7);
      final model = await leanModelOf(_FourFields(record, nested: nested),
          synthesizer: _synthesizer());
      final t = model.topName;
      final stimulus = [
        for (final bit in [LogicValue.zero, LogicValue.x, LogicValue.z])
          {'record': LogicValue.filled(72, bit)},
        {
          'record': LogicValue.ofIterable([
            for (var bit = 0; bit < 65; bit++)
              if (bit.isEven) LogicValue.one else LogicValue.z,
            for (var bit = 0; bit < 7; bit++)
              if (bit.isEven) LogicValue.x else LogicValue.zero
          ])
        }
      ];
      final guards = leanFourStateGuards(model, stimulus);
      if (guards == null) {
        return;
      }
      for (final (j, inputs) in stimulus.indexed) {
        record.put(inputs['record']);
        expect(model.top.output('result').value,
            model.vectors[j].outputs['result']);
      }
      checks.add(model, '''
$guards
theorem ${t}_fields {W V : Nat} (record : LV (V + W)) :
    ($t record).result =
      LV.append (LV.extract W V record) (LV.not (LV.extract 0 W record)) := by
  simp [${model.unfoldNames.join(', ')}] <;> rfl
#kernel_checked ${t}_fields
''');
      await Simulator.reset();
    }
    await checks.run();
  });

  // All selector and operand states remain symbolic, including unselected
  // unknown branches, partial agreement and equality's known-bit witnesses.
  test('symbolic mux and comparison regions bind through hierarchy', () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final model = await leanModelOf(
          _FourChoices(Logic(), Logic(width: 8), Logic(width: 8),
              nested: nested),
          synthesizer: _synthesizer());
      checks.add(model, _choiceBinding(model),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Compare raw X/Z results, not corrected/filtered expected vectors. Known
  // differences get their own exact agreement predicates and reference checks.
  test('mux and comparison replay exposes exact backend disagreement regions',
      () async {
    final checks = LeanChecks();
    var muxDifferences = 0;
    var equalityDifferences = 0;
    for (final w in [1, 8, 65]) {
      final dut =
          _FourChoices(Logic(), Logic(width: w), Logic(width: w), nested: true);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      final t = model.topName;
      final zero = LogicValue.filled(w, LogicValue.zero);
      final one = LogicValue.filled(w, LogicValue.one);
      final x = LogicValue.filled(w, LogicValue.x);
      final z = LogicValue.filled(w, LogicValue.z);
      final partial = LogicValue.ofIterable(
          [for (var bit = 0; bit < w - 1; bit++) LogicValue.x, LogicValue.one]);
      final sharedZ = LogicValue.ofIterable(
          [LogicValue.z, for (var bit = 1; bit < w; bit++) LogicValue.one]);
      final stimulus = w == 1
          ? fourStateAssignments({'select': 1, 'a': 1, 'b': 1})
          : [
              for (final select in [
                LogicValue.zero,
                LogicValue.one,
                LogicValue.x,
                LogicValue.z
              ])
                for (final (a, b) in [
                  (zero, zero),
                  (one, zero),
                  (x, zero),
                  (z, z),
                  (x, x),
                  (partial, zero),
                  (partial, partial),
                  (z, x),
                  (sharedZ, sharedZ)
                ])
                  {'select': select, 'a': a, 'b': b}
            ];
      final rtl = systemVerilogFourState(dut, stimulus);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      final guards = StringBuffer();
      for (final (j, inputs) in stimulus.indexed) {
        inputs.forEach(
            (name, value) => dut.input(name).srcConnection!.put(value));
        final rohd = {
          for (final port in dut.outputs.entries) port.key: port.value.value
        };
        final select = inputs['select']!;
        final a = inputs['a']!;
        final b = inputs['b']!;
        final bits = List.generate(w, (bit) => bit);
        final muxDiff = !select.isValid &&
            bits.any((bit) => a[bit] == LogicValue.z && b[bit] == LogicValue.z);
        final eqDiff = (!a.isValid || !b.isValid) &&
            bits.any(
                (bit) => a[bit].isValid && b[bit].isValid && a[bit] != b[bit]);
        muxDifferences += muxDiff ? 1 : 0;
        equalityDifferences += eqDiff ? 1 : 0;
        for (final port in rohd.keys) {
          if (eqDiff && (port == 'equal' || port == 'unequal')) {
            expect(rohd[port], LogicValue.x);
            expect(rtl[j][port],
                port == 'equal' ? LogicValue.zero : LogicValue.one);
          } else {
            expect(rohd[port], rtl[j][port], reason: 'W=$w case $j $port');
          }
        }
        final lc = LeanSynthesizer.fourStateLiteral(select);
        final la = LeanSynthesizer.fourStateLiteral(a);
        final lb = LeanSynthesizer.fourStateLiteral(b);
        String literal(LogicValue value) =>
            LeanSynthesizer.fourStateLiteral(value);
        final app = '($t $lc $la $lb)';
        guards
          ..writeln('#guard Spec.lvMuxPreserveZ $lc $la $lb = '
              '${literal(rtl[j]['chosen']!)}')
          ..writeln('#guard Spec.lvEqRohd $la $lb = ${literal(rohd['equal']!)}')
          ..writeln(
              '#guard Spec.lvNeRohd $la $lb = ${literal(rohd['unequal']!)}')
          ..writeln('#guard ($app.chosen == ${literal(rtl[j]['chosen']!)}) '
              '= ${!muxDiff}');
        for (final port in rtl[j].keys.where((p) => p != 'chosen')) {
          guards.writeln('#guard $app.$port = ${literal(rtl[j][port]!)}');
        }
      }
      checks.add(model, '$guards\n${_choiceBinding(model)}',
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    expect(muxDifferences, greaterThan(0));
    expect(equalityDifferences, greaterThan(0));
    await checks.run();
  });

  // Unknown inputs do not imply an all-X output: identical known mux
  // alternatives and a known equality mismatch each determine an answer.
  test('overly pessimistic mux and equality claims are rejected', () async {
    final model = await leanModelOf(
        _FourChoices(Logic(), Logic(width: 8), Logic(width: 8), nested: true),
        synthesizer: _synthesizer());
    final t = model.topName;
    final result = await (LeanChecks()..add(model, '''
theorem false_mux :
    ($t (LV.allX 1) (LV.ofBV 0#8) (LV.ofBV 0#8)).chosen = LV.allX 8 := by
  simp [${model.unfoldNames.join(', ')}, LV.mux, LV.allX, LV.ofBV, LV.known]
theorem false_equality :
    ($t (LV.ofBV 0#1) (LV.mk 1#8 2#8) (LV.ofBV 0#8)).equal = LV.allX 1 := by
  simp [${model.unfoldNames.join(', ')}, LV.eq, LV.allX, LV.ofBV, LV.known]
''')).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('unsolved goals'));
    expect(result.output, isNot(contains('Unknown identifier')));
    expect(result.output, isNot(contains('type mismatch')));
  });

  // A concrete mixed invalid-bit mask is not silently generalized to an
  // undeclared width-dependent X/Z pattern.
  test('symbolic mixed X/Z constants require an explicit supported pattern',
      () async {
    final dut = LeanTestDut('FourMixedLiteral', {'a': Logic(width: 2)},
        (inputs) => {'y': inputs['a']! & Const(LogicValue.ofString('1x'))});
    await expectLater(
        leanModelOf(dut,
            synthesizer: LeanSynthesizer(
                fourState: true,
                parameterization: (m) => identical(m, dut)
                    ? LeanParameterization(
                        values: const {'W': 2}, widths: {m.input('a'): _w})
                    : null)),
        throwsA(isA<LeanSynthesisException>().having(
            (e) => e.toString(), 'message', contains('Mixed X/Z constants'))));
  });
}
