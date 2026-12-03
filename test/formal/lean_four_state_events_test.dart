// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_four_state_events_test.dart
// Four-state direct-trigger events with separate RTL and ROHD interpretations.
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
const _rising = {(0, 1), (0, 2), (0, 3), (2, 1), (3, 1)};
const _falling = {(1, 0), (1, 2), (1, 3), (2, 0), (3, 0)};

enum _AsyncReset { zero, x, z, dynamicValue, constantPort }

class _EventRegisters extends Module {
  final _AsyncReset? resetKind;
  final bool activeLow;
  late final _EventRegisters? _child;

  _EventRegisters(
      Logic clk, Logic reset, Logic enable, Logic data, Logic resetValue,
      {bool nested = false, this.resetKind, this.activeLow = false})
      : super(
            definitionName:
                'FourEventRegisters_W${data.width}${nested ? 'Harness' : ''}'
                '${resetKind == null ? '' : 'Async${resetKind.name}'}'
                '${activeLow ? 'Low' : ''}') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    enable = addInput('enable', enable);
    data = addInput('data', data, width: data.width);
    resetValue = addInput('resetValue', resetValue, width: resetValue.width);
    final positive = addOutput('positive', width: data.width);
    final negative = addOutput('negative', width: data.width);
    if (nested) {
      _child = _EventRegisters(clk, reset, enable, data, resetValue,
          resetKind: resetKind, activeLow: activeLow);
      positive <= _child!.output('positive');
      negative <= _child.output('negative');
    } else {
      _child = null;
      final resetSignal = activeLow ? ~reset : reset;
      final value = resetKind == _AsyncReset.constantPort
          ? Const(0, width: data.width)
          : _constantReset ?? resetValue;
      positive <=
          flop(clk, data,
              reset: resetSignal,
              en: enable,
              asyncReset: resetKind != null,
              resetValue: value);
      Sequential.multi(
          [],
          [
            If(enable, then: [negative < data])
          ],
          negedgeTriggers: [clk],
          reset: resetSignal,
          asyncReset: resetKind != null,
          resetValues: {negative: value});
    }
  }

  _EventRegisters.atWidth(int width,
      {bool nested = false, _AsyncReset? resetKind, bool activeLow = false})
      : this(Logic()..put(0), Logic()..put(0), Logic()..put(0),
            Logic(width: width)..put(0), Logic(width: width)..put(0),
            nested: nested, resetKind: resetKind, activeLow: activeLow);

  LogicValue? get _constantReset => switch (resetKind) {
        null || _AsyncReset.dynamicValue => null,
        _AsyncReset.zero ||
        _AsyncReset.constantPort =>
          LogicValue.filled(input('data').width, LogicValue.zero),
        _AsyncReset.x => LogicValue.filled(input('data').width, LogicValue.x),
        _AsyncReset.z => LogicValue.filled(input('data').width, LogicValue.z),
      };

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('data').width
      }, widths: {
        input('data'): _w,
        input('resetValue'): _w,
      }, children: {
        if (_child != null) _child: {'W': _w}
      });
}

LeanSynthesizer _synthesizer() => LeanSynthesizer(
    eventDriven: true,
    fourState: true,
    parameterization: (m) => m is _EventRegisters ? m.parameters() : null);

String _binding(LeanModel model) {
  final t = model.topName;
  final kind = (model.top as _EventRegisters).resetKind;
  final activeLow = (model.top as _EventRegisters).activeLow;
  final reset = activeLow ? '(LV.not i.reset)' : 'i.reset';
  final history = 'previous_reset${activeLow ? '_inverted' : ''}';
  final spec = kind == null ? 'Spec.FourEvent' : 'Spec.FourAsync';
  final resetValue = switch (kind) {
    null || _AsyncReset.dynamicValue => 'i.resetValue',
    _AsyncReset.zero || _AsyncReset.constantPort => '(LV.ofBV 0#W)',
    _AsyncReset.x => '(LV.allX W)',
    _AsyncReset.z => '(LV.mk (BitVec.allOnes W) (BitVec.allOnes W))',
  };
  final child = model.topDefinition.result.modelStateElements.entries
      .where((e) => e.value is Module)
      .firstOrNull;
  final path = child == null ? '' : '${child.key}.';
  final unfold = model.unfoldNames
      .where((name) => !name.startsWith('Rohd.LV.'))
      .join(', ');
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final buf = StringBuffer('''
theorem ${t}_region {W : Nat} : $t.Valid W ↔ 0 < W := by
  simp only [$regions] <;> omega

def $t.eventInput {W : Nat} (i : $t.In W) : $spec.Input W :=
  ⟨i.clk, ⟨i.data, i.enable, $reset, $resetValue⟩⟩
''');
  for (final (port, rising) in [('positive', true), ('negative', false)]) {
    buf.writeln('''
def $t.${port}State {W : Nat} (s : $t.State W) : $spec.State W :=
  ⟨s.${path}previous_clk, ${kind == null ? '' : 's.$path$history, '}s.$path$port⟩

theorem ${t}_${port}_event {W : Nat} (s : $t.State W) (i : $t.In W) :
    $t.${port}State ($t.stepIn s i) =
      $spec.rtlNext $rising ($t.${port}State s) ($t.eventInput i) := by
  simp [$t.${port}State, $t.eventInput, $t.stepIn, $t.cycleIn, $unfold,
    $spec.rtlNext, ${kind == null ? '' : '$spec.triggered, '}Spec.FourRegister.rtlNext,
    Spec.FourRegister.tree, Spec.IfTree.rtl${kind == null ? '' : ', or_comm'}]

theorem ${t}_${port}_run {W : Nat} (s : $t.State W) (events : List ($t.In W)) :
    $t.${port}State ($t.runState s events) =
      events.foldl (fun state i => $spec.rtlNext $rising state
        ($t.eventInput i)) ($t.${port}State s) := by
  exact Spec.runState_refines $t.stepIn
    (fun state i => $spec.rtlNext $rising state ($t.eventInput i))
    $t.${port}State ${t}_${port}_event s events

#kernel_checked ${t}_${port}_event
#kernel_checked ${t}_${port}_run
${kind == null ? '' : '''
theorem ${t}_${port}_visible {W : Nat} (s : $t.State W) (i : $t.In W) :
    ($t.cycleIn s i).out.$port = s.$path$port := by
  simp [$t.cycleIn, $unfold]
#kernel_checked ${t}_${port}_visible
'''}
''');
  }
  buf.writeln('''
#kernel_checked LV.edge_known
#kernel_checked LV.edge_self
#kernel_checked ${t}_region
#kernel_checked Spec.FourEvent.rtl_hold
#kernel_checked Spec.FourEvent.held_clock
#kernel_checked Spec.FourEvent.rohd_invalid
#kernel_checked Spec.FourEvent.invalid_agrees_iff
#kernel_checked Spec.FourEvent.next_agrees
#kernel_checked Spec.FourEvent.runs_agree
#kernel_checked Spec.FourAsync.held
#kernel_checked Spec.FourAsync.rohd_invalid
#kernel_checked Spec.FourAsync.invalid_agrees_iff
#kernel_checked Spec.FourAsync.next_agrees
#kernel_checked Spec.FourAsync.runs_agree
#kernel_checked Spec.FourAsync.assertion
#kernel_checked Spec.FourAsync.release
#kernel_checked Spec.FourAsync.reset_recovery
#kernel_checked Spec.FourAsync.recovery_after_prefix
''');
  return buf.toString();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Payload rails and previous/current clocks are universally quantified.
  test('four-state event histories bind root and nested synchronous hardware',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final model = await leanModelOf(
          _EventRegisters.atWidth(8, nested: nested),
          synthesizer: _synthesizer());
      checks.add(model, _binding(model),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Both lowering paths retain raw state visibility and complete clock/reset
  // history; constant X/Z resets must remain symbolic on both rails.
  test('four-state asynchronous reset binds symbolic root and nested histories',
      () async {
    final checks = LeanChecks();
    for (final kind in _AsyncReset.values) {
      for (final nested in [false, true]) {
        final model = await leanModelOf(
            _EventRegisters.atWidth(8, nested: nested, resetKind: kind),
            synthesizer: _synthesizer());
        checks.add(model, _binding(model),
            imports: const ['Rohd.Spec.FourStateRegions']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // Inverted trigger history stores the actual NOT result: X/Z are not
  // Boolean-complemented or canceled before the edge comparison.
  test('active-low synchronous and asynchronous reset histories bind',
      () async {
    final checks = LeanChecks();
    for (final kind in [null, ..._AsyncReset.values]) {
      for (final nested in [false, true]) {
        final model = await leanModelOf(
            _EventRegisters.atWidth(8,
                nested: nested, resetKind: kind, activeLow: true),
            synthesizer: _synthesizer());
        checks.add(model, _binding(model),
            imports: const ['Rohd.Spec.FourStateRegions']);
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // A changing reset value is sampled on an assertion or clock edge, never
  // continuously while reset is high. Exercise both RTL domains and polarities.
  test('dynamic asynchronous values capture on events and hold between them',
      () async {
    final checks = LeanChecks();
    var heldValueChanges = 0;
    for (final fourState in [false, true]) {
      for (final activeLow in [false, true]) {
        for (final w in [1, 8, 65]) {
          final dut = _EventRegisters.atWidth(w,
              nested: true,
              resetKind: _AsyncReset.dynamicValue,
              activeLow: activeLow);
          final model = await leanModelOf(dut,
              synthesizer: LeanSynthesizer(
                  eventDriven: true,
                  fourState: fourState,
                  parameterization: (m) =>
                      m is _EventRegisters ? m.parameters() : null));
          final zero = LogicValue.filled(w, LogicValue.zero);
          final one = LogicValue.filled(w, LogicValue.one);
          final z = LogicValue.filled(w, LogicValue.z);
          final later = fourState ? z : zero;
          final events = <Map<String, LogicValue>>[];
          var current = {
            'clk': LogicValue.zero,
            'reset': activeLow ? LogicValue.one : LogicValue.zero,
            'enable': LogicValue.zero,
            'data': zero,
            'resetValue': zero
          };
          void event(Map<String, LogicValue> change) {
            if (activeLow && change.containsKey('reset')) {
              change = {...change, 'reset': ~change['reset']!};
            }
            current = {...current, ...change};
            events.add(current);
          }

          event({});
          event({'reset': LogicValue.one});
          event({'resetValue': one});
          final held = events.length - 1;
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'resetValue': later});
          final heldAgain = events.length - 1;
          event({'reset': LogicValue.zero});
          event({'data': zero, 'enable': LogicValue.one});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'reset': LogicValue.one});
          event({'resetValue': one});
          event({'reset': LogicValue.zero});
          event({'reset': LogicValue.one});
          final witnesses = <(int, LogicValue)>[];
          if (fourState) {
            final levels = fourStateValues(1).toList();
            for (final before in levels) {
              for (final after in levels) {
                event({'reset': LogicValue.zero});
                event({
                  'resetValue': zero,
                  'data': one,
                  'enable': LogicValue.one
                });
                event({'reset': LogicValue.one});
                event({'reset': LogicValue.zero});
                event({'clk': LogicValue.one});
                event({'clk': LogicValue.zero});
                current = {...current, 'reset': before};
                events.add(current);
                event({'data': zero});
                current = {...current, 'reset': after};
                events.add(current);
                final origin = activeLow ? ~before : before;
                final dest = activeLow ? ~after : after;
                final edge = _rising
                    .contains((levels.indexOf(origin), levels.indexOf(dest)));
                witnesses.add((
                  events.length - 1,
                  edge || origin == LogicValue.one ? zero : one
                ));
              }
            }
            event({'resetValue': one});
            event({'reset': LogicValue.zero});
            event({'reset': LogicValue.one});
          }
          final rtl = systemVerilogFourState(dut, events);
          if (rtl == null) {
            markTestSkipped('Icarus Verilog (iverilog) not found.');
            return;
          }
          final rohd = await rohdEventTrace(dut, events);
          for (final (j, expected) in witnesses) {
            expect(rtl[j], {'positive': expected, 'negative': expected},
                reason: 'raw reset pair at W=$w, activeLow=$activeLow');
          }
          for (final port in ['positive', 'negative']) {
            expect(rtl[held][port], zero);
            expect(rohd[held][port], zero);
            expect(rtl[heldAgain][port], one);
            expect(rohd[heldAgain][port], one);
            expect(rtl.last[port], one);
            expect(rohd.last[port], one);
            heldValueChanges += 2;
          }
          final guards = StringBuffer();
          String literal(LogicValue v) => LeanSynthesizer.fourStateLiteral(v);
          var previousClock = LogicValue.zero;
          var previousReset = LogicValue.zero;
          var prior = {'positive': z, 'negative': z};
          for (final (j, input) in events.indexed) {
            // Preserve all observations; vectorGuards already excludes
            // unrepresentable X/Z comparisons in two-state mode only.
            if (!fourState && j > 0) {
              expect(rtl[j].values.every((v) => v.isValid), isTrue);
            }
            model.addVector(input, rtl[j]);
            final clock = input['clk']!;
            final reset = activeLow ? ~input['reset']! : input['reset']!;
            final sample = '⟨${literal(clock)}, ⟨${literal(input['data']!)},'
                ' ${literal(input['enable']!)}, ${literal(reset)},'
                ' ${literal(input['resetValue']!)}⟩⟩';
            for (final (port, rising) in [
              ('positive', true),
              ('negative', false)
            ]) {
              guards.writeln('#guard (Spec.FourAsync.rohdNext $rising'
                  ' ⟨${literal(previousClock)}, ${literal(previousReset)},'
                  ' ${literal(prior[port]!)}⟩ $sample).value ='
                  ' ${literal(rohd[j][port]!)}');
            }
            previousClock = clock;
            previousReset = reset;
            prior = rohd[j];
          }
          checks.add(
              model,
              '${fourState ? _binding(model) : ''}\n'
              '${model.vectorGuards()}\n$guards',
              imports: const ['Rohd.Spec.FourStateRegions']);
          await Simulator.reset();
        }
      }
    }
    expect(heldValueChanges, 48);
    await checks.run();
  });

  // Change data/control in separate settled events. Reset transitions cover
  // every four-state pair; additional events expose held-invalid other triggers
  // and ensure an asserted reset cannot hide ROHD's stored poison.
  test('four-state asynchronous reset replays raw clock and reset events',
      () async {
    final checks = LeanChecks();
    var disagreements = 0;
    var poisonedWhileReset = 0;
    final states = fourStateValues(1).toList();
    for (final (w, kind) in [
      for (final w in [1, 8, 65]) (w, _AsyncReset.zero),
      (8, _AsyncReset.x),
      (8, _AsyncReset.z)
    ]) {
      final dut = _EventRegisters.atWidth(w, nested: true, resetKind: kind);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      final zero = LogicValue.filled(w, LogicValue.zero);
      final one = LogicValue.filled(w, LogicValue.one);
      final x = LogicValue.filled(w, LogicValue.x);
      final z = LogicValue.filled(w, LogicValue.z);
      final rv = dut._constantReset!;
      final events = <Map<String, LogicValue>>[];
      var current = {
        'clk': LogicValue.zero,
        'reset': LogicValue.zero,
        'enable': LogicValue.zero,
        'data': zero,
        'resetValue': zero
      };
      void event(Map<String, LogicValue> change) {
        current = {...current, ...change};
        events.add(current);
      }

      event({});
      final witnesses = <(int, int, int)>[];
      for (var before = 0; before < states.length; before++) {
        for (var after = 0; after < states.length; after++) {
          event({'clk': LogicValue.zero});
          event({'reset': LogicValue.zero});
          event({'reset': LogicValue.one});
          event({'reset': LogicValue.zero});
          event({'enable': LogicValue.one, 'data': one});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'reset': states[before]});
          event({'data': zero});
          event({'reset': states[after]});
          witnesses.add((events.length - 1, before, after));
        }
      }
      // Exercise invalid clock changes while reset is asserted, then reset
      // changes while an invalid clock is held. Neither may be level-masked.
      event({'clk': LogicValue.zero});
      event({'reset': LogicValue.zero});
      event({'reset': LogicValue.one});
      for (final clock in [LogicValue.x, LogicValue.z]) {
        event({'clk': clock});
        event({'data': z});
        event({'reset': LogicValue.zero});
        event({'reset': LogicValue.one});
      }
      event({'clk': LogicValue.zero});
      event({'reset': LogicValue.zero});
      event({'reset': LogicValue.one});
      event({'reset': LogicValue.zero});
      event({'data': z});
      event({'clk': LogicValue.one});
      event({'clk': LogicValue.zero});
      for (final reset in [LogicValue.x, LogicValue.z]) {
        event({'reset': reset});
        event({'data': one});
        event({'clk': LogicValue.one});
        event({'clk': LogicValue.zero});
      }
      event({'reset': LogicValue.zero});
      event({'enable': LogicValue.x});
      event({'clk': LogicValue.one});
      event({'reset': LogicValue.one});
      event({'clk': LogicValue.zero});
      event({'reset': LogicValue.zero});
      event({'enable': LogicValue.one, 'data': z});
      event({'clk': LogicValue.one});
      event({'clk': LogicValue.zero});

      final rtl = systemVerilogFourState(dut, events);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      for (final (index, before, after) in witnesses) {
        final expected = after == 1 && _rising.contains((before, after))
            ? rv
            : _rising.contains((before, after))
                ? zero
                : before == 1
                    ? rv
                    : one;
        for (final port in ['positive', 'negative']) {
          expect(rtl[index][port], expected,
              reason: 'reset $before → $after, $port, W=$w, reset=$kind');
        }
      }
      final rohd = await rohdEventTrace(dut, events);
      final guards = StringBuffer();
      String literal(LogicValue v) => LeanSynthesizer.fourStateLiteral(v);
      var previousClock = LogicValue.zero;
      var previousReset = LogicValue.zero;
      var prior = {'positive': z, 'negative': z};
      for (final (j, input) in events.indexed) {
        model.addVector(input, rtl[j]);
        final clock = input['clk']!;
        final reset = input['reset']!;
        final sample = '⟨${literal(clock)}, ⟨${literal(input['data']!)},'
            ' ${literal(input['enable']!)}, ${literal(reset)},'
            ' ${literal(rv)}⟩⟩';
        for (final (port, rising) in [
          ('positive', true),
          ('negative', false)
        ]) {
          final actual = rohd[j][port]!;
          guards.writeln('#guard (Spec.FourAsync.rohdNext $rising'
              ' ⟨${literal(previousClock)}, ${literal(previousReset)},'
              ' ${literal(prior[port]!)}⟩ $sample).value = ${literal(actual)}');
          if (actual != rtl[j][port]) {
            disagreements++;
          }
          if (reset == LogicValue.one && actual == x && rtl[j][port] != x) {
            poisonedWhileReset++;
          }
          if (clock == previousClock && reset == previousReset) {
            expect(actual, prior[port],
                reason: 'held triggers must not execute on data changes');
          }
        }
        previousClock = clock;
        previousReset = reset;
        prior = rohd[j];
      }
      expect(rohd.last, {'positive': z, 'negative': z},
          reason: 'valid capture after poisoned prefixes must recover');
      checks.add(model, '${_binding(model)}\n${model.vectorGuards()}\n$guards',
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    expect(disagreements, greaterThan(0));
    expect(poisonedWhileReset, greaterThan(0));
    await checks.run();
  });

  // A known asserted reset is not a continuous override, nor can reset
  // assertion recover ROHD while another trigger is held invalid.
  test('false four-state asynchronous reset visibility claims are rejected',
      () async {
    final model = await leanModelOf(
        _EventRegisters.atWidth(1, resetKind: _AsyncReset.zero),
        synthesizer: _synthesizer());
    final t = model.topName;
    final claims = [
      '''
theorem false_reset_mask :
    ($t.cycle { $t.init with positive := LV.allX 1 }
      (LV.ofBV 0#1) (LV.ofBV 1#1) (LV.ofBV 0#1)
      (LV.ofBV 0#1) (LV.ofBV 0#1)).out.positive = LV.ofBV 0#1 := by
  decide
''',
      '''
theorem false_unknown_clock_recovery :
    (Spec.FourAsync.rohdNext true
      ⟨LV.allX 1, LV.ofBV 0#1, LV.allX 1⟩
      ⟨LV.allX 1, ⟨LV.ofBV 0#1, LV.ofBV 0#1, LV.ofBV 1#1, LV.ofBV 0#1⟩⟩).value =
        LV.ofBV 0#1 := by
  decide
'''
    ];
    for (final claim in claims) {
      final result = await (LeanChecks()
            ..add(model, claim, imports: const ['Rohd.Spec.FourStateRegions']))
          .build();
      expect(result, isNotNull);
      expect(result!.exitCode, isNot(0));
      expect(result.output, contains('decide'));
      expect(result.output, isNot(contains('Unknown identifier')));
      expect(result.output, isNot(contains('type mismatch')));
    }
  });

  // Every clock pair gets a fresh zero state and stable one data, so an
  // incorrectly detected edge cannot hide behind an unchanged payload.
  test('all sixteen four-state clock transitions have raw edge witnesses',
      () async {
    final checks = LeanChecks();
    var disagreements = 0;
    var heldUnknowns = 0;
    final states = fourStateValues(1).toList();
    for (final w in [1, 8, 65]) {
      final dut = _EventRegisters.atWidth(w, nested: true);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      final zero = LogicValue.filled(w, LogicValue.zero);
      final one = LogicValue.filled(w, LogicValue.one);
      final z = LogicValue.filled(w, LogicValue.z);
      final events = <Map<String, LogicValue>>[];
      var current = {
        'clk': LogicValue.zero,
        'reset': LogicValue.zero,
        'enable': LogicValue.zero,
        'data': zero,
        'resetValue': zero
      };
      void event(Map<String, LogicValue> change) {
        current = {...current, ...change};
        events.add(current);
      }

      event({});
      final witnesses = <(int, int, int)>[];
      for (var before = 0; before < states.length; before++) {
        for (var after = 0; after < states.length; after++) {
          event({'reset': LogicValue.one, 'data': zero});
          event({'clk': LogicValue.zero});
          event({'clk': LogicValue.one});
          event({'clk': LogicValue.zero});
          event({'reset': LogicValue.zero, 'enable': LogicValue.one});
          event({'clk': states[before]});
          event({'data': one});
          event({'clk': states[after]});
          witnesses.add((events.length - 1, before, after));
        }
      }
      event({'reset': LogicValue.one});
      event({'clk': LogicValue.zero});
      event({'clk': LogicValue.one});
      event({'clk': LogicValue.zero});
      event({'reset': LogicValue.zero, 'data': z});
      event({'clk': LogicValue.one});
      event({'clk': LogicValue.zero});
      event({'enable': LogicValue.x});
      event({'clk': LogicValue.one});
      event({'reset': LogicValue.one, 'resetValue': one});
      event({'clk': LogicValue.zero});
      event({'clk': LogicValue.one});

      final rtl = systemVerilogFourState(dut, events);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      for (final (index, before, after) in witnesses) {
        expect(rtl[index]['positive'],
            _rising.contains((before, after)) ? one : zero,
            reason: '$before → $after rising-edge witness at W=$w');
        expect(rtl[index]['negative'],
            _falling.contains((before, after)) ? one : zero,
            reason: '$before → $after falling-edge witness at W=$w');
      }
      final rohd = await rohdEventTrace(dut, events);
      final guards = StringBuffer();
      String literal(LogicValue v) => LeanSynthesizer.fourStateLiteral(v);
      var previous = LogicValue.zero;
      var prior = {'positive': z, 'negative': z};
      for (final (j, input) in events.indexed) {
        model.addVector(input, rtl[j]);
        final clock = input['clk']!;
        final sample = '⟨${literal(clock)}, ⟨${literal(input['data']!)},'
            ' ${literal(input['enable']!)}, ${literal(input['reset']!)},'
            ' ${literal(input['resetValue']!)}⟩⟩';
        for (final (port, rising) in [
          ('positive', true),
          ('negative', false)
        ]) {
          final actual = rohd[j][port]!;
          guards.writeln('#guard (Spec.FourEvent.rohdNext $rising'
              ' ⟨${literal(previous)}, ${literal(prior[port]!)}⟩'
              ' $sample).value = ${literal(actual)}');
          if (actual != rtl[j][port]) {
            disagreements++;
          }
          if (clock == previous && !clock.isValid) {
            expect(actual, prior[port]);
            heldUnknowns++;
          }
        }
        prior = rohd[j];
        previous = clock;
      }
      checks.add(model, '${_binding(model)}\n${model.vectorGuards()}\n$guards',
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    expect(disagreements, greaterThan(0));
    expect(heldUnknowns, greaterThan(0));
    await checks.run();
  });

  // Two independent direct triggers must combine as Boolean edge predicates,
  // not as a proposition accidentally passed to the dual-rail selector.
  test('four-state multiple triggers combine positive and negative edges',
      () async {
    final model = await leanDutModel(
        'FourMultipleEvents', {'ca': 1, 'cb': 1, 'data': 8}, (i) {
      final q = Logic(name: 'q', width: 8);
      Sequential.multi([i['ca']!], [q < i['data']],
          negedgeTriggers: [i['cb']!]);
      return {'q': q};
    },
        synthesizer: LeanSynthesizer(
            eventDriven: true, fourState: true, genericWidths: true));
    final t = model.topName;
    final unfold = model.unfoldNames
        .where((name) => !name.startsWith('Rohd.LV.'))
        .join(', ');
    final x = LogicValue.filled(8, LogicValue.x);
    final z = LogicValue.filled(8, LogicValue.z);
    final one = LogicValue.filled(8, LogicValue.one);
    final events = [
      for (final (ca, cb, data) in [
        (LogicValue.zero, LogicValue.zero, x),
        (LogicValue.zero, LogicValue.zero, z),
        (LogicValue.x, LogicValue.zero, z),
        (LogicValue.x, LogicValue.zero, one),
        (LogicValue.x, LogicValue.one, one),
        (LogicValue.x, LogicValue.z, one),
      ])
        {'ca': ca, 'cb': cb, 'data': data}
    ];
    final rtl = systemVerilogFourState(model.top, events);
    if (rtl == null) {
      markTestSkipped('Icarus Verilog (iverilog) not found.');
      return;
    }
    for (final (j, input) in events.indexed) {
      model.addVector(input, rtl[j]);
    }
    final checks = LeanChecks()..add(model, '''
theorem ${t}_multi {w : Nat} (s : $t.State w) (ca cb : LV 1) (data : LV w) :
    ($t.step s ca cb data).q =
      (if LV.edge true s.previous_ca ca || LV.edge false s.previous_cb cb
        then data else s.q) := by
  simp [$unfold]
#kernel_checked ${t}_multi
${model.vectorGuards()}
''');
    await checks.run();
  });

  // Neither binary-only edge detection nor shared backend semantics is valid.
  test('false four-state edge and invalid-trigger claims are rejected',
      () async {
    final model = await leanModelOf(_EventRegisters.atWidth(1),
        synthesizer: _synthesizer());
    final claims = [
      '''
theorem false_binary_edge :
    LV.edge true (LV.ofBV 0#1) (LV.allX 1) = false := by
  simp [LV.edge, LV.same, LV.isTrue, LV.ofBV, LV.allX, LV.known]
''',
      '''
theorem false_rohd_partial_capture :
    (Spec.FourEvent.rohdNext true ⟨LV.ofBV 0#1, LV.ofBV 0#1⟩
      ⟨LV.allX 1, ⟨LV.ofBV 1#1, LV.ofBV 1#1, LV.ofBV 0#1, LV.ofBV 0#1⟩⟩).value =
        LV.ofBV 1#1 := by
  simp [Spec.FourEvent.rohdNext, LV.allX, LV.ofBV, LV.known, LV.ext_iff]
'''
    ];
    for (final claim in claims) {
      final result = await (LeanChecks()
            ..add(model, claim, imports: const ['Rohd.Spec.FourStateRegions']))
          .build();
      expect(result, isNotNull);
      expect(result!.exitCode, isNot(0));
      expect(result.output, contains('unsolved goals'));
      expect(result.output, isNot(contains('Unknown identifier')));
      expect(result.output, isNot(contains('type mismatch')));
    }
  });
}
