// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_dependent_width_test.dart
// Multi-parameter dependent types, viable regions, and hierarchical bindings.
//
// 2026 December 1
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
const _n = LeanWidthExpr.parameter('N');
const _l = LeanWidthExpr.parameter('L');
const _k = LeanWidthExpr.parameter('K');
const _zero = LeanWidthExpr.constant(0);
const _one = LeanWidthExpr.constant(1);
const _two = LeanWidthExpr.constant(2);
const _a = LeanWidthExpr.parameter('A');
const _e = LeanWidthExpr.parameter('E');

LeanWidthExpr _alignedExtent(LeanWidthExpr width, LeanWidthExpr alignment) =>
    (width % alignment).eq(_zero).choose(width, width.roundUpTo(alignment));

class _Packet extends Module {
  final int w;
  final int v;
  final int n;
  final int l;
  final int k;
  final bool reversed;
  late final BusSubset window;
  late final ReplicationOp repeated;

  _Packet(Logic a, Logic b, this.n, this.l, this.k, {this.reversed = false})
      : w = a.width,
        v = b.width,
        super(definitionName: 'DependentPacket') {
    a = addInput('a', a, width: w);
    b = addInput('b', b, width: v);
    window = BusSubset(a, reversed ? l + k - 1 : l, reversed ? l : l + k - 1);
    repeated = ReplicationOp(window.subset, n);
    addOutput('joined', width: w + v) <= [a, b].concat();
    addOutput('joinedThree', width: w + v + k) <=
        [a, b, window.subset].concat();
    addOutput('window', width: k) <= window.subset;
    addOutput('tiled', width: k * n) <= repeated.replicated;
  }

  LeanParameterization parameters(
          {bool wrongCount = false, bool wrongDirection = false}) =>
      LeanParameterization(values: {
        'W': w,
        'V': v,
        'N': n,
        'L': l,
        'K': k
      }, widths: {
        input('a'): _w,
        input('b'): _v
      }, slices: {
        window: LeanSlice(
            start: _l,
            length: _k,
            reversed: wrongDirection ? !reversed : reversed)
      }, replications: {
        repeated: wrongCount ? _n + const LeanWidthExpr.constant(1) : _n
      });
}

class _Registered extends Module {
  late final _Packet packet;
  final bool asynchronous;

  _Registered(int w, int v, int n, int l, int k,
      {this.asynchronous = false, bool reversed = false})
      : super(definitionName: 'DependentRegistered') {
    final a = addInput('a', Logic(width: w), width: w);
    final b = addInput('b', Logic(width: v), width: v);
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    packet = _Packet(a, b, n, l, k, reversed: reversed);
    addOutput('q', width: k * n) <=
        flop(clk, packet.output('tiled'),
            reset: reset, asyncReset: asynchronous);
  }

  LeanParameterization parameters({bool swapped = false}) {
    const w = LeanWidthExpr.parameter('width');
    const v = LeanWidthExpr.parameter('other');
    const n = LeanWidthExpr.parameter('copies');
    const l = LeanWidthExpr.parameter('offset');
    const k = LeanWidthExpr.parameter('length');
    return LeanParameterization(values: {
      'width': packet.w,
      'other': packet.v,
      'copies': packet.n,
      'offset': packet.l,
      'length': packet.k
    }, widths: {
      input('a'): w,
      input('b'): v
    }, children: {
      packet: {'W': swapped ? v : w, 'V': v, 'N': n, 'L': l, 'K': k}
    });
  }
}

class _Extended extends Module {
  final int width;
  final int total;
  final bool transport;
  late final Const padding;

  _Extended(this.width, this.total, {this.transport = false, Logic? data})
      : super(definitionName: 'DependentExtension') {
    final a = addInput('a', data ?? Logic(width: width), width: width);
    padding = Const(0, width: total - width);
    addOutput('extended', width: total) <= [padding, a].concat();
  }

  LeanParameterization parameters() {
    const w = LeanWidthExpr.parameter('W');
    const t = LeanWidthExpr.parameter('T');
    return LeanParameterization(values: {
      'W': width,
      'T': total
    }, widths: {
      input('a'): w,
      padding: t - w,
      if (transport) output('extended'): t
    }, widthEqualityProof: transport ? 'omega' : null);
  }
}

class _Metadata extends LogicStructure {
  final int codeWidth;
  Logic get flag => elements[0];
  Logic get code => elements[1];

  _Metadata(this.codeWidth, {String? name})
      : super([Logic(name: 'flag'), Logic(name: 'code', width: codeWidth)],
            name: name ?? 'metadata');

  @override
  _Metadata clone({String? name}) =>
      _Metadata(codeWidth, name: name ?? this.name);
}

class _Payload extends LogicStructure {
  final int dataWidth;
  final int codeWidth;
  Logic get data => elements[0];
  _Metadata get metadata => elements[1] as _Metadata;

  _Payload(this.dataWidth, this.codeWidth, {String? name})
      : super([Logic(name: 'data', width: dataWidth), _Metadata(codeWidth)],
            name: name ?? 'payload');

  @override
  _Payload clone({String? name}) =>
      _Payload(dataWidth, codeWidth, name: name ?? this.name);
}

class _StructuredChild extends Module {
  _Payload get transformed => output('transformed') as _Payload;

  _StructuredChild(_Payload payload)
      : super(definitionName: 'DependentStructuredChild') {
    payload = addTypedInput('payload', payload);
    final transformed = addTypedOutput('transformed', payload.clone);
    transformed.data <= ~payload.data;
    transformed.metadata.flag <= payload.metadata.flag;
    transformed.metadata.code <= payload.metadata.code;
  }

  LeanParameterization parameters() {
    final payload = input('payload') as _Payload;
    return LeanParameterization(
        values: {'W': payload.dataWidth, 'V': payload.codeWidth},
        widths: {payload.data: _w, payload.metadata.code: _v});
  }
}

class _StructuredHarness extends Module {
  late final _StructuredChild child;
  _Payload get registered => output('registered') as _Payload;

  _StructuredHarness(int width, int codeWidth,
      {Logic? clock, bool asynchronous = false})
      : super(definitionName: 'DependentStructuredHarness') {
    final payload = addTypedInput('payload', _Payload(width, codeWidth));
    final clk = addInput('clk', clock ?? Logic());
    final reset = addInput('reset', Logic());
    child = _StructuredChild(payload);
    addTypedOutput('view', payload.clone) <= child.transformed;
    addOutput('code', width: codeWidth) <= child.transformed.metadata.code;
    final registered = addTypedOutput('registered', payload.clone);
    Sequential(
        clk,
        reset: reset,
        asyncReset: asynchronous,
        [registered < child.transformed]);
  }

  LeanParameterization parameters({bool swapped = false}) {
    final payload = input('payload') as _Payload;
    return LeanParameterization(values: {
      'W': payload.dataWidth,
      'V': payload.codeWidth
    }, widths: {
      payload.data: _w,
      payload.metadata.code: _v,
      registered.data: _w,
      registered.metadata.code: _v
    }, children: {
      child: {'W': swapped ? _v : _w, 'V': swapped ? _w : _v}
    });
  }
}

class _RegionRegister extends Module {
  late final _Extended child;

  _RegionRegister(int width, int total, {Logic? clock})
      : super(definitionName: 'RegionRegister') {
    final a = addInput('a', Logic(width: width), width: width);
    final clk = addInput('clk', clock ?? Logic());
    final reset = addInput('reset', Logic());
    child = _Extended(width, total, transport: true, data: a);
    addOutput('q', width: total) <=
        flop(clk, child.output('extended'), reset: reset, asyncReset: true);
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'width': child.width,
        'total': child.total
      }, widths: {
        input('a'): const LeanWidthExpr.parameter('width')
      }, children: {
        child: {
          'W': const LeanWidthExpr.parameter('width'),
          'T': const LeanWidthExpr.parameter('total')
        }
      });
}

class _AlignedRegion extends Module {
  final int width;
  final int alignment;
  final bool assumeAligned;
  final bool rounded;
  late final ReplicationOp repeated;

  _AlignedRegion(this.width, this.alignment,
      {this.assumeAligned = true, this.rounded = false})
      : super(definitionName: 'AlignedRegion') {
    final a = addInput('a', Logic(width: alignment), width: alignment);
    repeated = ReplicationOp(a, width ~/ alignment);
    addOutput('out', width: width) <= repeated.replicated;
  }

  LeanParameterization parameters() => LeanParameterization(
      values: {'W': width, 'A': alignment},
      widths: {input('a'): _a, output('out'): rounded ? _w.roundUpTo(_a) : _w},
      replications: {repeated: _w ~/ _a},
      constraints: [if (assumeAligned) _a.divides(_w)],
      widthEqualityProof: '''
first
| rfl
| have hd : A ∣ W := by simp_all
  have ha : 0 < A := by omega
  have hm := Nat.div_mul_cancel hd
  have hdiv : (W + A - 1) / A = W / A :=
    (Nat.div_eq_iff ha).mpr (by omega)
  simp_all only [hdiv, Nat.mul_comm]
''');
}

class _Rounded extends Module {
  final int capacity;
  final int width;
  final int alignment;

  _Rounded(this.capacity, this.width, this.alignment)
      : super(definitionName: 'RoundedParameters') {
    final indexWidth = capacity <= 1 ? 1 : (capacity - 1).bitLength;
    final countWidth = capacity.bitLength;
    final roundedWidth = ((width + alignment - 1) ~/ alignment) * alignment;
    for (final (name, bits) in [
      ('index', indexWidth),
      ('count', countWidth),
      ('data', roundedWidth)
    ]) {
      final input = addInput(name, Logic(width: bits), width: bits);
      addOutput('${name}Out', width: bits) <= input;
    }
  }

  LeanParameterization parameters() {
    const c = LeanWidthExpr.parameter('C');
    const w = LeanWidthExpr.parameter('W');
    const a = LeanWidthExpr.parameter('A');
    return LeanParameterization(values: {
      'C': capacity,
      'W': width,
      'A': alignment
    }, widths: {
      input('index'): c.log2Ceil.max(const LeanWidthExpr.constant(1)),
      input('count'): c.bitLength,
      input('data'): w.roundUpTo(a)
    }, constraints: [
      const LeanWidthConstraint.less(_zero, c)
    ]);
  }
}

class _ProductChild extends Module {
  final int a;
  final int b;
  final int c;
  _ProductChild(Logic data, this.a, this.b, this.c)
      : super(definitionName: 'ProductChild') {
    data = addInput('data', data, width: data.width);
    addOutput('out', width: data.width) <= data;
  }

  LeanParameterization parameters() {
    const aExpr = LeanWidthExpr.parameter('A');
    const bExpr = LeanWidthExpr.parameter('B');
    const cExpr = LeanWidthExpr.parameter('C');
    return LeanParameterization(
        values: {'A': a, 'B': b, 'C': c},
        widths: {input('data'): (aExpr + bExpr) * cExpr});
  }
}

class _Transported extends Module {
  late final _ProductChild child;
  final bool incorrect;
  _Transported(int a, int b, int c, {this.incorrect = false})
      : super(definitionName: 'TransportedProducts') {
    final data =
        addInput('data', Logic(width: (a + b) * c), width: (a + b) * c);
    child = _ProductChild(data, a, b, c);
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    addOutput('out', width: data.width) <= child.output('out');
    addOutput('registered', width: data.width) <=
        flop(clk, child.output('out'), reset: reset, asyncReset: true);
  }

  LeanParameterization parameters() {
    const a = LeanWidthExpr.parameter('A');
    const b = LeanWidthExpr.parameter('B');
    const c = LeanWidthExpr.parameter('C');
    return LeanParameterization(values: {
      'A': child.a,
      'B': child.b,
      'C': child.c
    }, widths: {
      input('data'): incorrect ? a + b : a * c + b * c,
      output('out'): b * c + a * c
    }, children: {
      child: {'A': a, 'B': b, 'C': c}
    });
  }
}

class _ArithmeticRegions extends Module {
  final int width;
  final int alignment;
  final int limit;
  final int exponent;

  _ArithmeticRegions(Logic data, Logic mask, this.width, this.alignment,
      this.limit, this.exponent)
      : super(definitionName: 'ArithmeticRegions') {
    data = addInput('data', data, width: data.width);
    mask = addInput('mask', mask, width: mask.width);
    addOutput('inverted', width: data.width) <= ~data;
    addOutput('maskOut', width: mask.width) <= mask;
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': width,
        'A': alignment,
        'K': limit,
        'E': exponent
      }, widths: {
        input('data'): _alignedExtent(_w, _a),
        input('mask'): _k.min(_two.pow(_e))
      }, constraints: [
        _zero.lt(_w) & _zero.lt(_a) & _zero.lt(_k),
        _k.le(_two.pow(_e)),
        _a.divides(_w) | _zero.lt(_w % _a)
      ]);
}

class _ArithmeticHarness extends Module {
  late final _ArithmeticRegions child;

  _ArithmeticHarness(int width, int alignment, int limit, int exponent)
      : super(definitionName: 'ArithmeticHarness') {
    final values = {'W': width, 'A': alignment, 'K': limit, 'E': exponent};
    final dataWidth = _alignedExtent(_w, _a).evaluate(values).toInt();
    final maskWidth = _k.min(_two.pow(_e)).evaluate(values).toInt();
    final data = addInput('data', Logic(width: dataWidth), width: dataWidth);
    final mask = addInput('mask', Logic(width: maskWidth), width: maskWidth);
    child = _ArithmeticRegions(data, mask, width, alignment, limit, exponent);
    addOutput('inverted', width: dataWidth) <= child.output('inverted');
    addOutput('maskOut', width: maskWidth) <= child.output('maskOut');
  }

  LeanParameterization parameters() {
    const width = LeanWidthExpr.parameter('width');
    const alignment = LeanWidthExpr.parameter('alignment');
    const limit = LeanWidthExpr.parameter('limit');
    const exponent = LeanWidthExpr.parameter('exponent');
    return LeanParameterization(values: {
      'width': child.width,
      'alignment': child.alignment,
      'limit': child.limit,
      'exponent': child.exponent
    }, widths: {
      input('data'): _alignedExtent(width, alignment),
      input('mask'): limit.min(_two.pow(exponent))
    }, children: {
      child: {'W': width, 'A': alignment, 'K': limit, 'E': exponent}
    });
  }
}

LeanSynthesizer _synthesizer(
        {bool wrongCount = false,
        bool swapped = false,
        bool eventDriven = false,
        bool wrongDirection = false}) =>
    LeanSynthesizer(
        plainLocals: true,
        eventDriven: eventDriven,
        parameterization: (module) => switch (module) {
              _Packet() => module.parameters(
                  wrongCount: wrongCount, wrongDirection: wrongDirection),
              _Registered() => module.parameters(swapped: swapped),
              _Extended() => module.parameters(),
              _RegionRegister() => module.parameters(),
              _StructuredChild() => module.parameters(),
              _StructuredHarness() => module.parameters(swapped: swapped),
              _AlignedRegion() => module.parameters(),
              _Rounded() => module.parameters(),
              _Transported() => module.parameters(),
              _ProductChild() => module.parameters(),
              _ArithmeticRegions() => module.parameters(),
              _ArithmeticHarness() => module.parameters(),
              _ => null
            });

String _proofs(LeanModel model) {
  final t = model.topName;
  return '''
theorem ${t}_meaning {W V N L K : Nat} (h : $t.Valid W V N L K)
    (a : BitVec W) (b : BitVec V) :
    ($t (N := N) (L := L) (K := K) a b).joined.toNat =
      a.toNat * 2 ^ V + b.toNat ∧
    (∀ i, ($t (N := N) (L := L) (K := K) a b).window.getLsbD i =
      (decide (i < K) && a.getLsbD (L + i))) ∧
    ($t (N := N) (L := L) (K := K) a b).tiled =
      BitVec.replicate N (BitVec.extractLsb' L K a) :=
  ⟨Spec.concat_toNat a b, fun i => Spec.slice_bit a L K i, rfl⟩

theorem ${t}_three {W V N L K : Nat} (a : BitVec W) (b : BitVec V) :
    ($t (N := N) (L := L) (K := K) a b).joinedThree =
      a ++ b ++ BitVec.extractLsb' L K a := by rfl

theorem ${t}_viable {W V N L K : Nat} (h : $t.Valid W V N L K) :
    0 < W ∧ 0 < V ∧ 0 < N ∧ 0 < K ∧ L + K ≤ W := by
  simp only [$t.Valid] at h
  omega

theorem ${t}_exact_region {W V N L K : Nat} :
    $t.Valid W V N L K ↔
      0 < W ∧ 0 < V ∧ 0 < N ∧ 0 < K ∧ L + K ≤ W := by
  constructor
  · exact ${t}_viable
  · rintro ⟨hw, hv, hn, hk, hbound⟩
    have hp := Nat.mul_pos hk hn
    simp only [$t.Valid]
    omega

theorem ${t}_partition {W V N L K : Nat} :
    (0 < W ∧ 0 < V ∧ 0 < N ∧ 0 < K ∧ L + K ≤ W) ↔
      ($t.Valid W V N L K ∧ N = 1) ∨
      ($t.Valid W V N L K ∧ 1 < N) := by
  constructor
  · intro legal
    have h := ${t}_exact_region.mpr legal
    by_cases hn : N = 1
    · exact Or.inl ⟨h, hn⟩
    · exact Or.inr ⟨h, by omega⟩
  · intro h
    exact ${t}_exact_region.mp (h.elim And.left And.left)

theorem ${t}_disjoint {N : Nat} : ¬ (N = 1 ∧ 1 < N) := by omega
#kernel_checked ${t}_meaning
#kernel_checked ${t}_three
#kernel_checked ${t}_viable
#kernel_checked ${t}_exact_region
#kernel_checked ${t}_partition
#kernel_checked ${t}_disjoint
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Every tuple elaborates the same symbolic source despite interacting
  // slice bounds, independent input widths, and replication counts.
  test('dependent expressions prove entire viable parameter regions', () async {
    final hashes = <String>{};
    final checks = LeanChecks();
    for (final (w, v, n, l, k) in [
      (1, 3, 1, 0, 1),
      (8, 2, 3, 2, 4),
      (65, 64, 2, 1, 64),
      (200, 1, 5, 65, 128),
    ]) {
      final packet = _Packet(Logic(width: w), Logic(width: v), n, l, k);
      final model = await leanModelOf(packet, synthesizer: _synthesizer());
      hashes.add(model.topDefinition.contentHash);
      final result = model.topDefinition.result;
      expect(result.widthExpressionOf('joined'), '(W + V)');
      expect(result.widthExpressionOf('tiled'), '(K * N)');
      checks
        ..add(model, _proofs(model), imports: const ['Rohd.Spec.Gates'])
        ..add(model, model.sampledGuards(random: 12), suffix: 'Cosim');
      expectSystemVerilogAgrees(model);
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  // This checks child parameter substitution, dependent register state, and
  // reset laws, not general clock-waveform semantics.
  for (final asynchronous in [false, true]) {
    final resetKind = asynchronous ? 'async' : 'sync';
    test('dependent state composes with $resetKind reset', () async {
      final checks = LeanChecks();
      final hashes = <String>{};
      for (final (w, v, n, l, k) in [(8, 2, 3, 2, 4), (65, 1, 2, 1, 64)]) {
        final dut = _Registered(w, v, n, l, k, asynchronous: asynchronous);
        final model = await leanModelOf(dut, synthesizer: _synthesizer());
        final t = model.topName;
        hashes.add(model.topDefinition.contentHash);
        final child = model.definitions
            .firstWhere((d) => d.result.module is _Packet)
            .name;
        checks.add(model, '''
theorem ${t}_child_valid {width other copies offset length : Nat}
    (h : $t.Valid width other copies offset length) :
    $child.Valid width other copies offset length := by
  simp only [$t.Valid, $child.Valid] at *
  omega

theorem ${t}_reset {width other copies offset length : Nat}
    (s : $t.State width other copies offset length)
    (a : BitVec width) (b : BitVec other) (clk : BitVec 1) :
    ($t.step s a b clk 1#1).q = 0#(length * copies) := by
  simp [${model.unfoldNames.join(', ')}]
#kernel_checked ${t}_child_valid
#kernel_checked ${t}_reset
''');
        await Simulator.reset();
      }
      expect(hashes, hasLength(1));
      await checks.run();
    });
  }

  // The same symbolic reversed slice binds single-bit and wide windows,
  // including a nested register; simulation separately checks bit order.
  test('reversed slices have symbolic bounds and checked hierarchical bindings',
      () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final (width, offset, length) in [(1, 0, 1), (8, 2, 4), (65, 1, 64)]) {
      final model = await leanModelOf(
          _Registered(width, 2, 3, offset, length, reversed: true),
          synthesizer: _synthesizer());
      final t = model.topName;
      final child =
          model.definitions.firstWhere((d) => d.result.module is _Packet).name;
      hashes.add(model.topDefinition.contentHash);
      checks.add(model, '''
theorem ${child}_exact_region {W V N L K : Nat} :
    $child.Valid W V N L K ↔
      0 < W ∧ 0 < V ∧ 0 < N ∧ 0 < K ∧ L + K ≤ W := by
  constructor
  · intro h
    simp only [$child.Valid] at h
    omega
  · rintro ⟨hw, hv, hn, hk, hbound⟩
    have hp := Nat.mul_pos hk hn
    simp only [$child.Valid]
    omega

theorem ${child}_bits {W V N L K : Nat} (a : BitVec W) (b : BitVec V)
    (i : Nat) :
    ($child (N := N) (L := L) (K := K) a b).window.getLsbD i =
      (decide (i < K) && a.getLsbD (L + (K - 1 - i))) :=
  Spec.reverse_slice_bit a L K i

theorem ${t}_capture {width other copies offset length : Nat}
    (s : $t.State width other copies offset length)
    (a : BitVec width) (b : BitVec other) (clk : BitVec 1) :
    ($t.step s a b clk 0#1).q =
      BitVec.replicate copies (BitVec.extractLsb' offset length a).reverse := by
  simp [${model.unfoldNames.join(', ')}]
#kernel_checked ${child}_exact_region
#kernel_checked ${child}_bits
#kernel_checked ${t}_capture
#kernel_checked Spec.reverse_slice_involution
''', imports: const ['Rohd.Spec.Gates']);
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    final packet = await leanModelOf(
        _Packet(Logic(width: 8), Logic(width: 2), 3, 2, 4, reversed: true),
        synthesizer: _synthesizer());
    checks.add(packet, packet.sampledGuards(random: 12), suffix: 'Cosim');
    expectSystemVerilogAgrees(packet);
    await checks.run();
  });

  // Nested fields have independent widths; packing, child extraction, and
  // structured reset/capture share a single symbolic source per reset kind.
  test('fixed structured layouts have symbolic fields, offsets and resets',
      () async {
    final checks = LeanChecks();
    for (final asynchronous in [false, true]) {
      final hashes = <String>{};
      for (final (width, codeWidth) in [(1, 1), (8, 3), (65, 17)]) {
        final clock = SimpleClockGenerator(10).clk;
        final dut = _StructuredHarness(width, codeWidth,
            clock: clock, asynchronous: asynchronous);
        final model = await leanModelOf(dut, synthesizer: _synthesizer());
        final t = model.topName;
        final child = model.definitions
            .firstWhere((d) => d.result.module is _StructuredChild)
            .name;
        final elements = model.topDefinition.result.modelStateElements;
        String state(Logic leaf) =>
            elements.entries.singleWhere((e) => identical(e.value, leaf)).key;
        final data = state(dut.registered.data);
        final flag = state(dut.registered.metadata.flag);
        final code = state(dut.registered.metadata.code);
        hashes.add(model.topDefinition.contentHash);
        expect(model.topDefinition.result.widthExpressionOf('payload'),
            '((V + 1) + W)');
        checks.add(model, '''
theorem ${t}_region {W V : Nat} :
    $t.Valid W V ↔ 0 < W ∧ 0 < V := by
  simp only [$t.Valid]
  omega

theorem ${child}_fields {W V : Nat}
    (data : BitVec W) (code : BitVec V) (flag : BitVec 1) :
    ($child ((code ++ flag) ++ data)).transformed = (code ++ flag) ++ ~~~data := by
  simp (disch := omega) [$child, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le]

theorem ${t}_capture {W V : Nat} (s : $t.State W V)
    (data : BitVec W) (code : BitVec V) (flag : BitVec 1) (clk : BitVec 1) :
    ($t.step s ((code ++ flag) ++ data) clk 0#1).$data = ~~~data ∧
    ($t.step s ((code ++ flag) ++ data) clk 0#1).$flag = flag ∧
    ($t.step s ((code ++ flag) ++ data) clk 0#1).$code = code := by
  simp (disch := omega) [${model.unfoldNames.join(', ')}, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_append_eq_of_le]

theorem ${t}_reset {W V : Nat} (s : $t.State W V)
    (payload : BitVec ((V + 1) + W)) (clk : BitVec 1) :
    ($t.step s payload clk 1#1).$data = 0#W ∧
    ($t.step s payload clk 1#1).$flag = 0#1 ∧
    ($t.step s payload clk 1#1).$code = 0#V := by
  simp [${model.unfoldNames.join(', ')}]
#kernel_checked ${t}_region
#kernel_checked ${child}_fields
#kernel_checked ${t}_capture
#kernel_checked ${t}_reset
''');
        if (width == 8) {
          checks.add(model, await leanRandomCosim(model, clock),
              suffix: 'Cosim');
          expectSystemVerilogAgrees(model, clk: clock);
        }
        await Simulator.reset();
      }
      expect(hashes, hasLength(1));
    }
    await checks.run();
  });

  // Async assertion and release are separate events, with no sampling edge.
  test('symbolic structured async reset persists through release and no edge',
      () async {
    final dut = _StructuredHarness(8, 3, asynchronous: true);
    final model =
        await leanModelOf(dut, synthesizer: _synthesizer(eventDriven: true));
    final t = model.topName;
    final elements = model.topDefinition.result.modelStateElements;
    final data = elements.entries
        .singleWhere((e) => identical(e.value, dut.registered.data))
        .key;
    final checks = LeanChecks()..add(model, '''
theorem ${t}_release {W V : Nat} (s : $t.State W V)
    (payload : BitVec ((V + 1) + W)) (hr : s.previous_reset = 0#1) :
    ($t.step ($t.step s payload 0#1 1#1) payload 0#1 0#1).$data = 0#W := by
  simp [${model.unfoldNames.join(', ')}, hr]

theorem ${t}_no_edge {W V : Nat} (s : $t.State W V)
    (payload : BitVec ((V + 1) + W)) (hc : s.previous_clk = 1#1) :
    ($t.step s payload 1#1 0#1).$data = s.$data := by
  simp [${model.unfoldNames.join(', ')}, hc]
#kernel_checked ${t}_release
#kernel_checked ${t}_no_edge
''');
    for (final (payload, clk, reset, expected) in [
      (0xb3c, 0, 0, null),
      (0xb3c, 0, 1, 0),
      (0xb3c, 0, 0, 0),
      (0xb3c, 1, 0, 0xbc3),
      (0xb0f, 1, 0, 0xbc3)
    ]) {
      model.addVector({
        'payload': LogicValue.ofInt(payload, 12),
        'clk': LogicValue.ofInt(clk, 1),
        'reset': LogicValue.ofInt(reset, 1)
      }, {
        'view': LogicValue.ofInt(payload ^ 0xff, 12),
        'code': LogicValue.ofInt(5, 3),
        'registered': expected == null
            ? LogicValue.filled(12, LogicValue.x)
            : LogicValue.ofInt(expected, 12)
      });
    }
    checks.add(model, model.vectorGuards(), suffix: 'Events');
    expectSystemVerilogAgrees(model);
    await checks.run();
  });

  // Equal packed widths and equal seed field widths are not a layout proof.
  test('coincident structured field widths cannot justify swapped parameters',
      () async {
    final dut = _StructuredHarness(8, 8);
    await dut.build();
    expect(() => LeanModel(dut, synthesizer: _synthesizer(swapped: true)),
        throwsA(isA<LeanSynthesisException>()));
  });

  // A forward declaration cannot justify a reversed implementation.
  test('incorrect slice direction provenance is rejected', () async {
    final dut =
        _Packet(Logic(width: 8), Logic(width: 2), 3, 2, 4, reversed: true);
    await dut.build();
    expect(
        () => LeanModel(dut, synthesizer: _synthesizer(wrongDirection: true)),
        throwsA(isA<LeanSynthesisException>()));
  });

  // A plausible expression must match the hardware, not just its name.
  test('incorrect replication provenance is rejected', () async {
    final dut = _Packet(Logic(width: 8), Logic(width: 2), 3, 2, 4);
    await dut.build();
    expect(() => LeanModel(dut, synthesizer: _synthesizer(wrongCount: true)),
        throwsA(isA<LeanSynthesisException>()));
  });

  // Equal seed widths must not justify identifying independent parameters.
  test('coincidentally equal child parameters do not justify a binding',
      () async {
    final dut = _Registered(8, 8, 3, 2, 4);
    await dut.build();
    expect(() => LeanModel(dut, synthesizer: _synthesizer(swapped: true)),
        throwsA(isA<LeanSynthesisException>()));
  });

  test('declared region rejects a configuration outside its assumptions',
      () async {
    final dut = _Packet(Logic(width: 8), Logic(width: 2), 3, 2, 4);
    await dut.build();
    final synthesizer = LeanSynthesizer(parameterization: (module) {
      final p = (module as _Packet).parameters();
      return LeanParameterization(
          values: p.values,
          widths: p.widths,
          slices: p.slices,
          replications: p.replications,
          constraints: [const LeanWidthConstraint.equal(_l, _zero)]);
    });
    expect(() => LeanModel(dut, synthesizer: synthesizer),
        throwsA(isA<LeanSynthesisException>()));
  });

  // The internal padding width must be positive, not just the output width.
  test('subtracted widths retain the internal viability constraint', () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final (width, total) in [(1, 2), (8, 65), (65, 200)]) {
      final model = await leanModelOf(_Extended(width, total),
          synthesizer: _synthesizer());
      final t = model.topName;
      hashes.add(model.topDefinition.contentHash);
      checks
        ..add(model, '''
theorem ${t}_region {W T : Nat} :
    $t.Valid W T ↔ 0 < W ∧ W < T := by
  simp only [$t.Valid]
  omega

theorem ${t}_extension {W T : Nat} (a : BitVec W) :
    ($t (T := T) a).extended.toNat = a.toNat := by
  simp [$t, BitVec.toNat_append]

theorem ${t}_size {W T : Nat} (h : $t.Valid W T) :
    (T - W) + W = T := by
  have hr := ${t}_region.mp h
  omega
#kernel_checked ${t}_region
#kernel_checked ${t}_extension
#kernel_checked ${t}_size
''')
        ..add(model, model.sampledGuards(random: 12), suffix: 'Cosim');
      expectSystemVerilogAgrees(model);
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  // The actual output type is T, not (T-W)+W. Validity evidence justifies
  // a bit-preserving cast, including in child and clock-event evaluations.
  test('region assumptions transport widths through hierarchy and events',
      () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final (width, total) in [(1, 2), (65, 200)]) {
      final dut = _RegionRegister(width, total);
      final model = await leanModelOf(dut,
          synthesizer: LeanSynthesizer(
              eventDriven: true,
              parameterization: (m) => switch (m) {
                    _Extended() => m.parameters(),
                    _RegionRegister() => m.parameters(),
                    _ => null
                  }));
      final t = model.topName;
      final child = model.definitions
          .firstWhere((d) => d.result.module is _Extended)
          .name;
      hashes.add(model.topDefinition.contentHash);
      expect(model.topDefinition.result.requiresValidity, isTrue);
      expect(model.topDefinition.result.widthExpressionOf('q'), 'total');
      checks.add(model, '''
theorem ${child}_region {W T : Nat} :
    $child.Valid W T ↔ 0 < W ∧ W < T := by
  simp only [$child.Valid]
  omega

theorem ${child}_bits {W T : Nat} (h : $child.Valid W T) (a : BitVec W) :
    ($child h a).extended.toNat = a.toNat := by
  simp [$child, BitVec.toNat_append]

theorem ${t}_capture {width total : Nat}
    (h : $t.Valid width total) (s : $t.State width total)
    (a : BitVec width) (hc : s.previous_clk = 0#1) :
    ($t.step h s a 1#1 0#1).q.toNat = a.toNat := by
  simp [${model.unfoldNames.join(', ')}, hc, BitVec.toNat_append]

theorem ${t}_release {width total : Nat}
    (h : $t.Valid width total) (s : $t.State width total)
    (a : BitVec width) (hc : s.previous_clk = 0#1)
    (hr : s.previous_reset = 0#1) :
    ($t.step h ($t.step h s a 0#1 1#1) a 0#1 0#1).q.toNat = 0 := by
  simp [${model.unfoldNames.join(', ')}, hc, hr]
#kernel_checked ${child}_region
#kernel_checked ${child}_bits
#kernel_checked ${t}_capture
#kernel_checked ${t}_release
''');
      // Separate input events establish async reset before capture.
      for (final (clk, reset, expected) in [
        (0, 0, null),
        (0, 1, 0),
        (0, 0, 0),
        (1, 0, 1)
      ]) {
        model.addVector({
          'a': LogicValue.ofInt(1, width),
          'clk': LogicValue.ofInt(clk, 1),
          'reset': LogicValue.ofInt(reset, 1)
        }, {
          'q': expected == null
              ? LogicValue.filled(total, LogicValue.x)
              : LogicValue.ofInt(expected, total)
        });
      }
      checks.add(model, model.vectorGuards(), suffix: 'Events');
      expectSystemVerilogAgrees(model);
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  // Divisibility is a proved premise, never inferred from an aligned seed.
  test('divisibility casts require an actual symbolic region proof', () async {
    final checks = LeanChecks();
    for (final rounded in [false, true]) {
      final model = await leanModelOf(_AlignedRegion(24, 8, rounded: rounded),
          synthesizer: _synthesizer());
      final t = model.topName;
      checks
        ..add(model, '''
theorem ${t}_meaning {W A : Nat} (h : $t.Valid W A) (a : BitVec A) :
    ($t h a).out.toNat = (BitVec.replicate (W / A) a).toNat := by
  simp [$t]
#kernel_checked ${t}_meaning
''')
        ..add(model, model.sampledGuards(random: 8), suffix: 'Cosim');
      expectSystemVerilogAgrees(model);
      await Simulator.reset();
    }
    await checks.run();
    final broken = await leanModelOf(
        _AlignedRegion(24, 8, assumeAligned: false),
        synthesizer: _synthesizer());
    final rejected =
        await (LeanChecks()..add(broken, '#check ${broken.topName}')).build();
    expect(rejected, isNotNull);
    expect(rejected!.exitCode, isNot(0),
        reason: 'Seed alignment cannot establish an all-parameter cast.');
  });

  // Physical-state transition guards must pass the same checked region
  // evidence as combinational tables and complete input-event traces.
  test('proof-carrying cycle models replay physical transitions', () async {
    final clock = SimpleClockGenerator(10).clk;
    final model = await leanModelOf(_RegionRegister(1, 2, clock: clock),
        synthesizer: LeanSynthesizer(
            parameterization: (m) => switch (m) {
                  _Extended() => m.parameters(),
                  _RegionRegister() => m.parameters(),
                  _ => null
                }));
    await (LeanChecks()
          ..add(model, await leanExhaustiveTransitions(model, clock)))
        .run();
  });

  // The cut preserves conditional/power port types and transports the
  // child's four region axes into differently named parent parameters.
  test('written contracts compose over symbolic arithmetic regions', () async {
    final hardware = await leanModelOf(_ArithmeticHarness(65, 8, 129, 8),
        synthesizer: _synthesizer());
    final abstracted = await hardware.abstracted([
      LeanContract('ArithmeticGate',
          appliesTo: (m) => m is _ArithmeticRegions,
          outputs: (_) => {'inverted': '~~~data', 'maskOut': 'mask'},
          proof: 'simp')
    ]);
    final checks = LeanChecks()
      ..add(
          hardware,
          '${abstracted.linkCheck}\n'
          '#kernel_checked ${hardware.topName}_is_${abstracted.topName}',
          others: [abstracted]);
    for (final obligation in abstracted.contractObligations) {
      checks.add(
          obligation.model,
          '${obligation.body}\n'
          '#kernel_checked ${obligation.model.topName}_meets_ArithmeticGate',
          others: obligation.others);
    }
    await checks.run();
  });

  // Powers of two, their neighbors, exact multiples and remainders all
  // instantiate the same source; the library laws quantify over parameters.
  test('logarithmic and rounded parameters have general capacity laws',
      () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final (capacity, width, alignment) in [
      (1, 1, 1),
      (2, 8, 4),
      (3, 9, 4),
      (7, 63, 8),
      (8, 64, 8),
      (9, 65, 8),
      (65, 129, 16)
    ]) {
      final model = await leanModelOf(_Rounded(capacity, width, alignment),
          synthesizer: _synthesizer());
      final t = model.topName;
      hashes.add(model.topDefinition.contentHash);
      checks
        ..add(model, '''
theorem ${t}_region (C W A : Nat) :
    $t.Valid C W A ↔ 0 < C ∧ 0 < W ∧ 0 < A := by
  constructor
  · intro h
    simp only [$t.Valid] at h
    have ha : 0 < A := by omega
    have hw : W ≠ 0 := by
      intro hz
      subst W
      have zero : Spec.roundUp 0 A = 0 := by
        simp [Spec.roundUp, Spec.ceilDiv, Nat.sub_lt ha, Nat.div_eq_of_lt]
      simp only [Spec.roundUp, Spec.ceilDiv] at zero
      omega
    omega
  · rintro ⟨hc, hw, ha⟩
    have hcount : 0 < Spec.bitLength C := by
      simp [Spec.bitLength, Nat.ne_of_gt hc]
    have hrounded := Spec.roundUp_bounds (n := W) ha
    have hindex : 0 < max (Spec.ceilLog2 C) 1 :=
      Nat.lt_of_lt_of_le (by decide) (Nat.le_max_right _ _)
    simp only [$t.Valid]
    simp only [Spec.bitLength] at hcount
    simp only [Spec.roundUp, Spec.ceilDiv] at hrounded
    simp only [Spec.ceilLog2] at hindex
    omega

theorem ${t}_capacities (C W A : Nat) (hc : 0 < C) (ha : 0 < A) :
    C ≤ 2 ^ Spec.ceilLog2 C ∧
    C < 2 ^ Spec.bitLength C ∧
    W ≤ Spec.roundUp W A ∧ Spec.roundUp W A < W + A :=
  ⟨Spec.index_capacity hc, Spec.count_capacity hc, Spec.roundUp_bounds ha⟩

theorem ${t}_minimal (C k : Nat) (hc : 0 < C) :
    (Spec.ceilLog2 C ≤ k ↔ C ≤ 2 ^ k) ∧
    (Spec.bitLength C ≤ k ↔ C < 2 ^ k) :=
  ⟨Spec.ceilLog2_le_iff hc, Spec.bitLength_le_iff hc⟩

theorem ${t}_meaning {C W A : Nat}
    (index : BitVec (max (Spec.ceilLog2 C) 1))
    (count : BitVec (Spec.bitLength C))
    (data : BitVec (Spec.roundUp W A)) :
    ($t (C := C) (W := W) (A := A) index count data).indexOut = index ∧
    ($t (C := C) (W := W) (A := A) index count data).countOut = count ∧
    ($t (C := C) (W := W) (A := A) index count data).dataOut = data := by
  exact ⟨rfl, rfl, rfl⟩
#kernel_checked ${t}_capacities
#kernel_checked ${t}_region
#kernel_checked ${t}_minimal
#kernel_checked ${t}_meaning
#kernel_checked Spec.floorLog2_region
#kernel_checked Spec.ceilDiv_le_iff
#kernel_checked Spec.roundDown_bounds
#kernel_checked Spec.roundUp_multiple
''', imports: const ['Rohd.Spec.Widths'])
        ..add(model, model.sampledGuards(random: 8), suffix: 'Cosim');
      expectSystemVerilogAgrees(model);
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  test('algebraic width transports compose through child ports and registers',
      () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final (a, b, c) in [(1, 2, 1), (2, 3, 4), (8, 9, 5)]) {
      final model =
          await leanModelOf(_Transported(a, b, c), synthesizer: _synthesizer());
      final t = model.topName;
      hashes.add(model.topDefinition.contentHash);
      checks.add(model, '''
theorem ${t}_identity {A B C : Nat} (s : $t.State A B C)
    (data : BitVec (A * C + B * C)) (clk reset : BitVec 1) :
    ($t.out s data clk reset).out.toNat = data.toNat := by
  simp [${model.unfoldNames.join(', ')}]

theorem ${t}_reset {A B C : Nat} (s : $t.State A B C)
    (data : BitVec (A * C + B * C)) (clk : BitVec 1) :
    ($t.step s data clk 1#1).registered.toNat = 0 := by
  simp [${model.unfoldNames.join(', ')}]
#kernel_checked ${t}_identity
#kernel_checked ${t}_reset
''');
      final bits = (a + b) * c;
      for (final value in [
        BigInt.zero,
        BigInt.one,
        (BigInt.one << bits) - BigInt.one
      ]) {
        final data = LogicValue.ofBigInt(value, bits);
        model.addVector(
            {'data': data, 'clk': LogicValue.zero, 'reset': LogicValue.one},
            {'out': data, 'registered': LogicValue.ofInt(0, bits)});
      }
      checks.add(model, model.vectorGuards(), suffix: 'Cosim');
      expectSystemVerilogAgrees(model);
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  test('a sampled equality is not an algebraic width transport', () async {
    final dut = _Transported(2, 3, 1, incorrect: true);
    await dut.build();
    expect(() => LeanModel(dut, synthesizer: _synthesizer()),
        throwsA(isA<LeanSynthesisException>()));
  });

  test('zero divisors and alignments fail explicitly', () {
    const n = LeanWidthExpr.parameter('N');
    const d = LeanWidthExpr.parameter('D');
    for (final expression in [n ~/ d, n % d, n.ceilDiv(d), n.roundUpTo(d)]) {
      expect(() => expression.evaluate({'N': 8, 'D': 0}), throwsArgumentError);
    }
  });

  // Two independent elaborations check the binding, not the region proof.
  // All four axes and both residue regions remain quantified in Lean.
  test('compound arithmetic regions compose without parameter sweeps',
      () async {
    final checks = LeanChecks();
    final hashes = <String>{};
    for (final (width, alignment, limit, exponent) in [
      (64, 8, 8, 3),
      (65, 8, 129, 8)
    ]) {
      final model = await leanModelOf(
          _ArithmeticHarness(width, alignment, limit, exponent),
          synthesizer: _synthesizer());
      hashes.add(model.topDefinition.contentHash);
      final t = model.topName;
      final child = model.definitions
          .firstWhere((d) => d.result.module is _ArithmeticRegions)
          .name;
      checks
        ..add(model, '''
theorem ${child}_region {W A K E : Nat} :
    $child.Valid W A K E ↔
      0 < W ∧ 0 < A ∧ 0 < K ∧ K ≤ 2 ^ E := by
  constructor
  · intro h
    simp only [$child.Valid] at h
    omega
  · rintro ⟨hw, ha, hk, hcapacity⟩
    have hsize : 0 < (if W % A = 0 then W else Spec.roundUp W A) := by
      split
      · exact hw
      · exact Nat.lt_of_lt_of_le hw (Spec.roundUp_bounds ha).1
    have hmask := Spec.positive_min.mpr ⟨hk, Nat.two_pow_pos E⟩
    have hpartition : A ∣ W ∨ 0 < W % A := by
      rcases Spec.residue_partition (n := W) ha with hzero | hresidue
      · exact Or.inl (Nat.dvd_of_mod_eq_zero hzero)
      · exact Or.inr hresidue.1
    simp only [Spec.roundUp, Spec.ceilDiv] at hsize
    simp only [$child.Valid]
    omega

theorem ${child}_partition {W A K E : Nat} :
    $child.Valid W A K E ↔
      ($child.Valid W A K E ∧ A ∣ W) ∨
      ($child.Valid W A K E ∧ 0 < W % A ∧ W % A < A) := by
  constructor
  · intro h
    have ha := (${child}_region.mp h).2.1
    rcases Spec.residue_partition (n := W) ha with hz | hr
    · exact Or.inl ⟨h, Nat.dvd_of_mod_eq_zero hz⟩
    · exact Or.inr ⟨h, hr⟩
  · intro h
    exact h.elim And.left And.left

theorem ${child}_disjoint {W A : Nat} :
    ¬ (A ∣ W ∧ 0 < W % A ∧ W % A < A) := by
  rw [Spec.divisible_iff_zero_residue]
  omega

theorem ${child}_extent {W A : Nat} (ha : 0 < A) :
    (if W % A = 0 then W else Spec.roundUp W A) = Spec.roundUp W A := by
  by_cases hz : W % A = 0
  · have he := (Spec.roundUp_exact_iff ha).mpr (Nat.dvd_of_mod_eq_zero hz)
    simp [hz, he]
  · simp [hz]

theorem ${t}_region {width alignment limit exponent : Nat} :
    $t.Valid width alignment limit exponent ↔
      0 < width ∧ 0 < alignment ∧ 0 < limit ∧ limit ≤ 2 ^ exponent := by
  have hc := @${child}_region width alignment limit exponent
  simp only [$t.Valid, $child.Valid] at *
  omega

theorem ${t}_meaning {width alignment limit exponent : Nat}
    (h : $t.Valid width alignment limit exponent)
    (data : BitVec (if width % alignment = 0 then width
        else Spec.roundUp width alignment))
    (mask : BitVec (min limit (2 ^ exponent))) :
    ($t (width := width) (alignment := alignment)
      (limit := limit) (exponent := exponent) data mask).inverted = ~~~data ∧
    ($t (width := width) (alignment := alignment)
      (limit := limit) (exponent := exponent) data mask).maskOut = mask := by
  exact ⟨rfl, rfl⟩
#kernel_checked ${child}_region
#kernel_checked ${child}_partition
#kernel_checked ${child}_disjoint
#kernel_checked ${child}_extent
#kernel_checked ${t}_region
#kernel_checked ${t}_meaning
#kernel_checked Spec.quotient_region
#kernel_checked Spec.quotient_remainder
#kernel_checked Spec.remainder_region
#kernel_checked Spec.congruence_periodic
#kernel_checked Spec.min_max_sum
#kernel_checked Spec.min_region
#kernel_checked Spec.max_region
#kernel_checked Spec.subtraction_region
#kernel_checked Spec.bounded_subtraction
#kernel_checked Spec.power_positive_region
''', imports: const ['Rohd.Spec.Widths'])
        ..add(model, model.sampledGuards(random: 8), suffix: 'Cosim');
      expectSystemVerilogAgrees(model);
      await Simulator.reset();
    }
    expect(hashes, hasLength(1));
    await checks.run();
  });

  // Evaluator agreement includes large integers, zero exponents, strict
  // residue boundaries, Boolean nesting, and parameter substitution.
  test('basic arithmetic and predicate evaluation agree with Lean', () async {
    final model =
        await leanModelOf(_Rounded(8, 64, 8), synthesizer: _synthesizer());
    final body = StringBuffer();
    for (final (value, divisor, exponent) in [
      (0, 1, 0),
      (1, 1, 128),
      (7, 3, 5),
      (64, 8, 2),
      (65, 8, 8)
    ]) {
      final values = {'W': value, 'A': divisor, 'E': exponent};
      final arguments = {
        for (final entry in values.entries)
          entry.key: LeanWidthExpr.constant(entry.value)
      };
      for (final expression in [
        _w % _a,
        _w.pow(_e),
        _two.pow(_e),
        _w.min(_a),
        _alignedExtent(_w, _a),
        _w.le(_a).choose(_one, _two)
      ]) {
        final expected = expression.evaluate(values);
        body.writeln(
            '#guard ${expression.substitute(arguments).lean} = $expected');
      }
      final aligned = _a.divides(_w);
      final predicates = [
        aligned,
        _w.ne(_zero),
        ~aligned,
        aligned | _zero.lt(_w % _a),
        aligned & _w.le(_a),
        aligned.implies((_w % _a).eq(_zero)),
        aligned.iff((_w % _a).eq(_zero)),
        _w.congruentTo(_w + _a, _a)
      ];
      for (final predicate in predicates) {
        final expected = predicate.holds(values);
        final instantiated = predicate.substitute(arguments).lean;
        body.writeln('#guard (decide ($instantiated)) = $expected');
      }
    }
    await (LeanChecks()..add(model, body.toString())).run();
  });

  // A true disjunct or selected branch cannot conceal undefined arithmetic.
  test('region composition propagates every divisor requirement', () async {
    final always = _zero.eq(_zero);
    final undefined = (_w % _zero).eq(_zero);
    expect(() => (always | undefined).holds({'W': 8}), throwsArgumentError);
    expect(() => always.choose(_one, _w ~/ _zero).evaluate({'W': 8}),
        throwsArgumentError);
    expect(() => _zero.divides(_w).holds({'W': 8}), throwsArgumentError);
    expect((always | undefined).requirements.single.lean, '0 < 0');
    expect(always.choose(_one, _w ~/ _zero).requirements.single.lean, '0 < 0');

    final outsideCapacity = _ArithmeticHarness(8, 2, 9, 3);
    await outsideCapacity.build();
    expect(() => LeanModel(outsideCapacity, synthesizer: _synthesizer()),
        throwsA(isA<LeanSynthesisException>()));

    final dut = _ArithmeticHarness(8, 2, 4, 2);
    await dut.build();
    final synthesizer = LeanSynthesizer(parameterization: (module) {
      if (module is _ArithmeticRegions) {
        final p = module.parameters();
        return LeanParameterization(
            values: p.values,
            widths: p.widths,
            constraints: [always | undefined]);
      }
      return module is _ArithmeticHarness ? module.parameters() : null;
    });
    expect(() => LeanModel(dut, synthesizer: synthesizer), throwsArgumentError);
  });

  // Cross-check each operator's Dart evaluation against Lean, including
  // zero, powers of two, exact multiples, and a non-power-of-two alignment.
  test('rounded expression evaluation agrees with Lean at region boundaries',
      () async {
    final model =
        await leanModelOf(_Rounded(8, 64, 8), synthesizer: _synthesizer());
    final body = StringBuffer();
    for (final (value, divisor) in [
      (0, 1),
      (1, 1),
      (2, 3),
      (7, 3),
      (8, 4),
      (9, 4),
      (63, 8),
      (64, 8),
      (65, 8),
      (200, 17)
    ]) {
      const n = LeanWidthExpr.parameter('N');
      const d = LeanWidthExpr.parameter('D');
      final arguments = {
        'N': LeanWidthExpr.constant(value),
        'D': LeanWidthExpr.constant(divisor)
      };
      for (final expression in [
        n ~/ d,
        n.ceilDiv(d),
        n.roundUpTo(d),
        n.roundDownTo(d),
        n.log2Floor,
        n.log2Ceil,
        n.bitLength,
        n.log2Ceil.max(const LeanWidthExpr.constant(1))
      ]) {
        final expected = expression.evaluate({'N': value, 'D': divisor});
        body.writeln(
            '#guard ${expression.substitute(arguments).lean} = $expected');
      }
    }
    await (LeanChecks()..add(model, body.toString())).run();
  });

  // Repeated concatenation and multiplication describe the same width,
  // but the generated value initially has an additively spelled type.
  test('constant coefficients transport concatenation without resizing',
      () async {
    final checks = LeanChecks();
    for (final width in [1, 65]) {
      final model = await leanDutModel(
          'CoefficientWidth',
          {'data': width},
          (i) => {
                'out': [i['data']!, i['data']!, i['data']!].concat()
              }, synthesizer: LeanSynthesizer(parameterization: (module) {
        if (!module.inputs.containsKey('data') ||
            !module.outputs.containsKey('out')) {
          return null;
        }
        const w = LeanWidthExpr.parameter('W');
        return LeanParameterization(values: {
          'W': width
        }, widths: {
          module.input('data'): w,
          module.output('out'): w * const LeanWidthExpr.constant(3)
        });
      }));
      final t = model.topName;
      checks
        ..add(model, '''
theorem ${t}_bits {W : Nat} (data : BitVec W) :
    ($t data).out.toNat = (data ++ data ++ data).toNat := by
  simp [$t]
#kernel_checked ${t}_bits
''')
        ..add(model, model.sampledGuards(random: 8), suffix: 'Cosim');
      expectSystemVerilogAgrees(model);
      await Simulator.reset();
    }
    await checks.run();
  });
}
