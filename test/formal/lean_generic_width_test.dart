// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_generic_width_test.dart
// Symbolic-width Lean models: signals that are transported, or computed with
// operations that are the same at every width, are proved correct for every
// width at once.
//
// 2026 November 24
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Lean checks take minutes when nothing has been checked before.
@TestOn('vm')
@Timeout(Duration(minutes: 20))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import 'lean_rohd_test_helpers.dart';

/// A one-entry ready/valid buffer. The payload `d` is only stored and
/// forwarded; a bit of the `tag` is also selected, so its width matters.
class _Buffer extends Module {
  Logic get q => output('q');
  Logic get qTag => output('qTag');
  Logic get qValid => output('qValid');
  Logic get dReady => output('dReady');

  _Buffer(Logic clk, Logic reset, Logic valid, Logic ready, Logic d, Logic tag,
      {super.name = 'buffer'})
      : super(definitionName: 'LeanGeneric_Buffer') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    valid = addInput('valid', valid);
    ready = addInput('ready', ready);
    d = addInput('d', d, width: d.width);
    tag = addInput('tag', tag, width: tag.width);
    final occupied = Logic(name: 'occupied');
    final held = Logic(name: 'held', width: d.width);
    final heldTag = Logic(name: 'heldTag', width: tag.width);
    Sequential(
        clk,
        [
          If(valid & (~occupied | ready), then: [
            occupied < 1,
            held < d,
            heldTag < tag,
          ], orElse: [
            If(ready, then: [occupied < 0]),
          ]),
        ],
        reset: reset);
    addOutput('q', width: d.width) <= held;
    addOutput('qTag', width: tag.width) <= heldTag;
    addOutput('qValid') <= occupied;
    addOutput('dReady') <= ~occupied | ready;
    addOutput('bypass', width: d.width) <= mux(occupied, held, d);
    addOutput('tagLow') <= heldTag[0];
  }
}

/// Two buffers in series.
class _TwoBuffers extends Module {
  _TwoBuffers(
      Logic clk, Logic reset, Logic valid, Logic ready, Logic d, Logic tag)
      : super(definitionName: 'LeanGeneric_TwoBuffers') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    valid = addInput('valid', valid);
    ready = addInput('ready', ready);
    d = addInput('d', d, width: d.width);
    tag = addInput('tag', tag, width: tag.width);
    final secondReady = Logic(name: 'secondReady');
    final first =
        _Buffer(clk, reset, valid, secondReady, d, tag, name: 'first');
    final second = _Buffer(clk, reset, first.qValid, ready, first.q, first.qTag,
        name: 'second');
    secondReady <= second.dReady;
    addOutput('q', width: d.width) <= second.q;
    addOutput('qValid') <= second.qValid;
    addOutput('dReady') <= first.dReady;
  }
}

/// A buffer fed with a slice of a wider input, so its payload width is
/// fixed by the parent.
class _SlicedBuffer extends Module {
  _SlicedBuffer(Logic clk, Logic reset, Logic valid, Logic ready, Logic x)
      : super(definitionName: 'LeanGeneric_SlicedBuffer') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    valid = addInput('valid', valid);
    ready = addInput('ready', ready);
    x = addInput('x', x, width: 8);
    final buffer =
        _Buffer(clk, reset, valid, ready, x.getRange(0, 4), x.getRange(4, 7));
    addOutput('q', width: 4) <= buffer.q;
    addOutput('qValid') <= buffer.qValid;
  }
}

LeanSynthesizer _generic() => LeanSynthesizer(genericWidths: true);

Future<LeanModel> _buffer(int width, {Logic? clk, bool generic = true}) =>
    leanModelOf(
        _Buffer(
            clk ?? Logic(name: 'clk'),
            Logic(name: 'reset'),
            Logic(name: 'valid'),
            Logic(name: 'ready'),
            Logic(name: 'd', width: width),
            Logic(name: 'tag', width: 3)),
        synthesizer: generic ? _generic() : null);

Future<LeanModel> _twoBuffers(int width, {Logic? clk}) => leanModelOf(
    _TwoBuffers(
        clk ?? Logic(name: 'clk'),
        Logic(name: 'reset'),
        Logic(name: 'valid'),
        Logic(name: 'ready'),
        Logic(name: 'd', width: width),
        Logic(name: 'tag', width: 3)),
    synthesizer: _generic());

void main() {
  tearDownAll(closeLeanSession);

  tearDown(() async {
    await Simulator.reset();
  });

  group('symbolic width inference', () {
    test('transported payloads are symbolic; sliced signals are not', () async {
      final result = (await _buffer(8)).topDefinition.result;
      expect(result.widthParameters, ['w_d']);
      expect(result.widthParameterOf('d'), 'w_d');
      expect(result.widthParameterOf('q'), 'w_d');
      expect(result.widthParameterOf('bypass'), 'w_d');
      // A bit of the tag is selected and the controls are tested.
      expect(result.widthParameterOf('tag'), isNull);
      expect(result.widthParameterOf('qTag'), isNull);
      expect(result.widthParameterOf('clk'), isNull);
      expect(result.widthParameterOf('valid'), isNull);
      final source = (await _buffer(8)).topDefinition.source;
      expect(source, contains('{w_d : Nat}'));
      expect(source, contains('(d : BitVec w_d) (tag : BitVec 3)'));
      expect(source, contains('held : BitVec w_d'));
      expect(source, contains('0#w_d'));
    });

    test('instances of every width are the same definition', () async {
      final single = <String>{};
      final composed = <String>{};
      for (final width in [1, 2, 8, 64, 200]) {
        single.add((await _buffer(width)).topDefinition.contentHash);
        composed.add((await _twoBuffers(width)).topDefinition.contentHash);
      }
      expect(single, hasLength(1));
      expect(composed, hasLength(1));
      // With concrete widths every instance is a different definition.
      expect((await _buffer(1, generic: false)).topDefinition.contentHash,
          isNot((await _buffer(8, generic: false)).topDefinition.contentHash));
    });

    test('operations that are the same at every width stay symbolic', () async {
      Future<LeanModel> computed(int width) => leanDutModel(
              'LeanGeneric_Computed', {'sel': 1, 'a': width, 'b': width}, (i) {
            final a = i['a']!;
            final b = i['b']!;
            return {'y': mux(i['sel']!, a + 3, b & ~a), 'more': a.gt(b)};
          }, synthesizer: _generic());
      final model = await computed(5);
      expect(model.topDefinition.widthParameters, ['w_a']);
      expect(model.topDefinition.source, contains('3#w_a'));
      expect((await computed(64)).topDefinition.contentHash,
          model.topDefinition.contentHash);
    });

    test('a constant that depends on the width is a different definition',
        () async {
      // The generator, not the gate, varies with the width here, so the
      // instances must not be mistaken for one definition.
      Future<LeanModel> offset(int width) => leanDutModel('LeanGeneric_Offset',
          {'a': width}, (i) => {'y': i['a']! + Const(width - 1, width: width)},
          synthesizer: _generic());
      expect((await offset(4)).topDefinition.widthParameters, ['w_a']);
      expect((await offset(4)).topDefinition.contentHash,
          isNot((await offset(8)).topDefinition.contentHash));
    });

    test('slicing a signal fixes its width', () async {
      final model = await leanDutModel(
          'LeanGeneric_Sliced',
          {'sel': 1, 'a': 5, 'b': 5},
          (i) => {
                'y': mux(i['sel']!, i['a']!, i['b']!),
                'low': i['a']!.getRange(0, 2),
              },
          synthesizer: _generic());
      expect(model.topDefinition.widthParameters, isEmpty);
    });

    test('independent payloads get separate parameters; mixing joins them',
        () async {
      final separate = await leanDutModel(
          'LeanGeneric_Separate',
          {'sel': 1, 'a': 4, 'b': 4, 'c': 4, 'e': 4},
          (i) => {
                'x': mux(i['sel']!, i['a']!, i['b']!),
                'y': mux(i['sel']!, i['c']!, i['e']!),
              },
          synthesizer: _generic());
      final result = separate.topDefinition.result;
      expect(result.widthParameters, ['w_a', 'w_c']);
      expect(result.widthParameterOf('b'), 'w_a');
      expect(result.widthParameterOf('e'), 'w_c');
      expect(result.widthParameterOf('x'), 'w_a');
      expect(result.widthParameterOf('y'), 'w_c');
    });

    test('a parent that slices fixes the width of a generic child', () async {
      final model = await leanModelOf(
          _SlicedBuffer(
              Logic(name: 'clk'),
              Logic(name: 'reset'),
              Logic(name: 'valid'),
              Logic(name: 'ready'),
              Logic(name: 'x', width: 8)),
          synthesizer: _generic());
      expect(model.topDefinition.widthParameters, isEmpty);
      expect(model.definitions.first.widthParameters, ['w_d']);
      expect(model.topDefinition.source,
          contains('buffer : ${model.definitions.first.name}.State 4'));
    });
  });

  group('proofs for every payload width', () {
    test('a buffer stores, holds, and never drops a payload', () async {
      final clk = SimpleClockGenerator(10).clk;
      final model = await _buffer(8, clk: clk);
      final t = model.topName;
      final guards = await leanRandomCosim(model, clk);
      await expectLeanProofs(model, '''
$guards
/-- An empty buffer captures an offered payload, of any width. -/
theorem ${t}_accept {w : Nat} (s : $t.State w) (clk ready : BitVec 1)
    (d : BitVec w) (tag : BitVec 3) (hEmpty : s.occupied = 0#1) :
    ($t.step s clk 0#1 1#1 ready d tag).held = d ∧
    ($t.step s clk 0#1 1#1 ready d tag).occupied = 1#1 := by
  ${model.bv1CasesTactic(using: ['hEmpty'])}

/-- A full, stalled buffer keeps its payload. -/
theorem ${t}_hold {w : Nat} (s : $t.State w) (clk valid : BitVec 1)
    (d : BitVec w) (tag : BitVec 3) (hFull : s.occupied = 1#1) :
    ($t.step s clk 0#1 valid 0#1 d tag).held = s.held ∧
    ($t.out s clk 0#1 valid 0#1 d tag).dReady = 0#1 := by
  ${model.bv1CasesTactic(using: ['hFull'])}

/-- In every state: a payload offered while the buffer reports ready is the
one it holds next. Nothing accepted is lost or altered. -/
theorem ${t}_no_loss {w : Nat} (s : $t.State w) (clk ready : BitVec 1)
    (d : BitVec w) (tag : BitVec 3)
    (hReady : ($t.out s clk 0#1 1#1 ready d tag).dReady = 1#1) :
    ($t.step s clk 0#1 1#1 ready d tag).held = d := by
  obtain ⟨occupied, held, heldTag⟩ := s
  revert hReady
  ${model.bv1CasesTactic()}

${model.kernelCheckedAudit('${t}_no_loss')}
/-- The 8-bit instance simulated above is this theorem at `w = 8`. -/
example (s : $t.State 8) (clk ready : BitVec 1) (d : BitVec 8)
    (tag : BitVec 3) (hEmpty : s.occupied = 0#1) :
    ($t.step s clk 0#1 1#1 ready d tag).held = d :=
  (${t}_accept s clk ready d tag hEmpty).1
''');
    });

    test('two composed buffers deliver a payload in exactly two cycles',
        () async {
      final checks = LeanChecks();
      // The one definition is co-simulated against ROHD at two widths.
      for (final width in [1, 8]) {
        final clk = SimpleClockGenerator(10).clk;
        final model = await _twoBuffers(width, clk: clk);
        final guards =
            await leanRandomCosim(model, clk, cycles: 64, seed: width);
        checks.add(model, guards, suffix: 'Cosim_W$width');
        await Simulator.reset();
      }
      final model = await _twoBuffers(8);
      final t = model.topName;
      checks.add(
          model,
          '''
theorem ${t}_latency {w : Nat} (s : $t.State w) (c0 c1 c2 v1 v2 : BitVec 1)
    (d0 d1 d2 : BitVec w) (t0 t1 t2 : BitVec 3)
    (h0 : s.first.occupied = 0#1) (h1 : s.second.occupied = 0#1) :
    ($t.out ($t.step ($t.step s c0 0#1 1#1 1#1 d0 t0) c1 0#1 v1 1#1 d1 t1)
        c2 0#1 v2 1#1 d2 t2).q = d0 ∧
    ($t.out ($t.step ($t.step s c0 0#1 1#1 1#1 d0 t0) c1 0#1 v1 1#1 d1 t1)
        c2 0#1 v2 1#1 d2 t2).qValid = 1#1 := by
  ${model.bv1CasesTactic(using: ['h0', 'h1'])}

/-- Not a cycle earlier. -/
theorem ${t}_not_early {w : Nat} (s : $t.State w) (c0 c1 v1 r1 : BitVec 1)
    (d0 d1 : BitVec w) (t0 t1 : BitVec 3)
    (h0 : s.first.occupied = 0#1) (h1 : s.second.occupied = 0#1) :
    ($t.out ($t.step s c0 0#1 1#1 1#1 d0 t0) c1 0#1 v1 r1 d1 t1).qValid
      = 0#1 := by
  ${model.bv1CasesTactic(using: ['h0', 'h1'])}
''',
          suffix: 'Proofs');
      await checks.run();
    });
  }, timeout: const Timeout.factor(4));
}
