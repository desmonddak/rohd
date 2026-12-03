// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_four_state_completion_test.dart
// No-default Case regions, symbolic CaseZ schemas and event contracts.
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

const _h = LeanWidthExpr.parameter('H');
const _l = LeanWidthExpr.parameter('L');
const _w = LeanWidthExpr.parameter('W');
const _modes = {
  'plain': (false, false, false, -1),
  'priorityCase': (false, true, false, -1),
  'uniqueCase': (true, false, false, -1),
  'exactUnique': (true, false, true, -1),
  'masked': (false, false, false, 0),
  'maskedPriority': (false, true, false, 0),
  'maskedUnique': (true, false, false, 0),
  'badWildcard': (false, false, false, 2),
};

LeanCaseZPattern _pattern(int index, {bool wrong = false}) => LeanCaseZPattern([
      (
        _h,
        wrong
            ? LogicValue.zero
            : switch (index) {
                0 => LogicValue.one,
                1 => LogicValue.z,
                _ => LogicValue.x
              }
      ),
      (_l, index == 1 ? LogicValue.one : LogicValue.z)
    ]);

String _arms(String port, {String subject = 's'}) {
  final (_, _, exact, pattern) = _modes[port]!;
  if (pattern < 0) {
    return '[⟨LV.same $subject p, ${exact ? 'true' : 'p.known'}, a⟩,'
        ' ⟨LV.same $subject q, ${exact ? 'true' : 'q.known'}, b⟩]';
  }
  final first = '(${_pattern(pattern).lean})';
  final second = '(${_pattern(1).lean})';
  return '[⟨LV.matchZ $subject $first, Spec.caseZAdmissible $first, a⟩,'
      ' ⟨LV.matchZ $subject $second, Spec.caseZAdmissible $second, b⟩]';
}

class _Family extends Module {
  final int high;
  final int low;
  final List<Const> patterns = [];
  _Family? child;

  _Family(this.high, this.low, Logic s, Logic p, Logic q, Logic a, Logic b,
      Logic prior,
      {bool nested = false})
      : super(
            definitionName: 'CaseFamily_H${high}_L${low}_W${a.width}'
                '_Nested$nested') {
    s = addInput('subject', s, width: s.width);
    p = addInput('p', p, width: p.width);
    q = addInput('q', q, width: q.width);
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    prior = addInput('prior', prior, width: prior.width);
    if (nested) {
      child = _Family(high, low, s, p, q, a, b, prior);
      for (final port in child!.outputs.entries) {
        addOutput(port.key, width: port.value.width) <= port.value;
      }
      return;
    }
    for (var index = 0; index < 3; index++) {
      patterns.add(Const([
        LogicValue.filled(
            high,
            switch (index) {
              0 => LogicValue.one,
              1 => LogicValue.z,
              _ => LogicValue.x
            }),
        LogicValue.filled(low, index == 1 ? LogicValue.one : LogicValue.z)
      ].concat()));
    }
    for (final mode in _modes.entries) {
      final (unique, priority, exact, pattern) = mode.value;
      final out = addOutput(mode.key, width: a.width);
      final items = [
        CaseItem(pattern < 0 ? p : patterns[pattern], [out < a]),
        CaseItem(pattern < 0 ? q : patterns[1], [out < b])
      ];
      final type = unique
          ? ConditionalType.unique
          : priority
              ? ConditionalType.priority
              : ConditionalType.none;
      Combinational([
        out < prior,
        if (pattern < 0)
          Case(s, items, exactMatch: exact, conditionalType: type)
        else
          CaseZ(s, items, conditionalType: type)
      ]);
    }
  }

  LeanParameterization parameters({bool wrong = false, bool unused = false}) =>
      LeanParameterization(values: {
        'H': high,
        'L': low,
        'W': input('a').width
      }, widths: {
        for (final port in ['subject', 'p', 'q']) input(port): _h + _l,
        for (final port in ['a', 'b', 'prior']) input(port): _w,
      }, caseZPatterns: {
        for (final (index, value) in patterns.indexed)
          value: _pattern(index, wrong: wrong && index == 0),
        if (unused)
          Const(0): LeanCaseZPattern(
              [(const LeanWidthExpr.constant(1), LogicValue.zero)])
      }, children: {
        if (child != null) child!: {'H': _h, 'L': _l, 'W': _w}
      });
}

class _Storage extends Module {
  final bool asynchronous;
  final bool activeLow;

  _Storage(Logic clk, Logic reset, Logic enable, Logic data, Logic resetValue,
      {required this.asynchronous,
      required this.activeLow,
      bool reference = false})
      : super(
            definitionName: 'CaseStorage_W${data.width}'
                '_A${asynchronous}_L${activeLow}_Reference$reference') {
    clk = addInput('clk', clk);
    reset = addInput('reset', reset);
    enable = addInput('enable', enable);
    data = addInput('data', data, width: data.width);
    resetValue = addInput('resetValue', resetValue, width: resetValue.width);
    final q = addOutput('q', width: data.width);
    final normalized = activeLow ? ~reset : reset;
    if (reference) {
      Sequential(
          clk,
          [
            If(enable, then: [q < data])
          ],
          reset: normalized,
          resetValues: {q: resetValue},
          asyncReset: asynchronous);
    } else {
      q <=
          flop(clk, data,
              en: enable,
              reset: normalized,
              resetValue: resetValue,
              asyncReset: asynchronous);
    }
  }

  LeanParameterization parameters() => LeanParameterization(
      values: {'W': input('data').width},
      widths: {input('data'): _w, input('resetValue'): _w, output('q'): _w});
}

class _Parent extends Module {
  final int high;
  final int low;
  late final _Family family;
  late final _Storage storage;

  _Parent(this.high, this.low, int w,
      {required bool asynchronous, required bool activeLow})
      : super(
            definitionName: 'CaseParent_H${high}_L${low}_W$w'
                '_A${asynchronous}_L$activeLow') {
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    final enable = addInput('enable', Logic());
    final s = addInput('subject', Logic(width: high + low), width: high + low);
    final p = addInput('p', Logic(width: high + low), width: high + low);
    final q = addInput('q', Logic(width: high + low), width: high + low);
    final a = addInput('a', Logic(width: w), width: w);
    final b = addInput('b', Logic(width: w), width: w);
    final prior = addInput('prior', Logic(width: w), width: w);
    final rv = addInput('resetValue', Logic(width: w), width: w);
    family = _Family(high, low, s, p, q, a, b, prior);
    for (final port in family.outputs.entries) {
      addOutput(port.key, width: w) <= port.value;
    }
    storage = _Storage(clk, reset, enable, family.output('maskedUnique'), rv,
        asynchronous: asynchronous, activeLow: activeLow);
    addOutput('registered', width: w) <= storage.output('q');
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'H': high,
        'L': low,
        'W': input('a').width
      }, widths: {
        for (final port in ['subject', 'p', 'q']) input(port): _h + _l,
        for (final port in ['a', 'b', 'prior', 'resetValue']) input(port): _w
      }, children: {
        family: {'H': _h, 'L': _l, 'W': _w},
        storage: {'W': _w}
      });
}

LeanSynthesizer _synthesizer({bool wrong = false, bool unused = false}) =>
    LeanSynthesizer(
        fourState: true,
        eventDriven: true,
        plainLocals: true,
        parameterization: (module) => switch (module) {
              _Family() => module.parameters(wrong: wrong, unused: unused),
              _Storage() => module.parameters(),
              _Parent() => module.parameters(),
              _ => null
            });

String _binding(LeanModel model) {
  final t = model.topName;
  final regions = model.definitions
      .where((definition) => definition.result.hasExplicitParameters)
      .map((definition) => '${definition.name}.Valid')
      .join(', ');
  const inputs = '(s p q : LV (H + L)) (a b prior : LV W)';
  const args = 's p q a b prior';
  final buf = StringBuffer('''
theorem ${t}_region {H L W : Nat} :
    $t.Valid H L W ↔ 0 < H + L ∧ 0 < W := by
  simp only [$regions] <;> omega
#kernel_checked ${t}_region
''');
  for (final mode in _modes.entries) {
    final (unique, priority, exact, _) = mode.value;
    final port = mode.key;
    final arms = '$t.${port}Arms (H := H) (L := L) $args';
    final selector = exact ? 'true' : 's.known';
    buf.writeln('''
def $t.${port}Arms {H L W : Nat} $inputs : List (Spec.CaseChain.Arm W) :=
  ${_arms(port)}

theorem ${t}_${port}_binding {H L W : Nat} $inputs :
    ($t $args).$port = Spec.CaseChain.rtl ($arms) prior := by
  simp [${model.definitionNames.join(', ')}, $t.${port}Arms, Spec.CaseChain.rtl]

theorem ${t}_${port}_agreement {H L W : Nat} $inputs :
    ($t $args).$port =
        Spec.CaseChain.rohdNoDefault $unique $priority $selector ($arms) prior ↔
      Spec.CaseChain.noDefaultSafe $unique $priority $selector ($arms) = true ∨
        ($t $args).$port = LV.allX W := by
  rw [${t}_${port}_binding]
  exact Spec.CaseChain.no_default_agrees_iff _ _ _ _ _

theorem ${t}_${port}_defined {H L W : Nat} (valid : $t.Valid H L W) $inputs :
    (Spec.CaseChain.rohdNoDefault $unique $priority $selector ($arms) prior).known = true ↔
      Spec.CaseChain.noDefaultSafe $unique $priority $selector ($arms) = true ∧
        (($t $args).$port).known = true := by
  rw [${t}_${port}_binding]
  exact Spec.CaseChain.no_default_defined_iff (${t}_region.mp valid).2 _ _ _ _ _
#kernel_checked ${t}_${port}_binding
#kernel_checked ${t}_${port}_agreement
#kernel_checked ${t}_${port}_defined
''');
  }
  buf.writeln('''
#kernel_checked Spec.CaseChain.no_default_refinement
#kernel_checked Spec.CaseChain.no_default_missing
#kernel_checked Spec.caseZ_known_match
#kernel_checked Spec.caseZ_admissible_bits
''');
  return buf.toString();
}

_Family _family(int high, int low, int w, {bool nested = false}) => _Family(
    high,
    low,
    Logic(width: high + low),
    Logic(width: high + low),
    Logic(width: high + low),
    Logic(width: w),
    Logic(width: w),
    Logic(width: w),
    nested: nested);

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // Every branch has a preceding assignment: absence of a Case default
  // imposes a match obligation, not a license to model a latch as all X.
  test('no-default and symbolic CaseZ regions bind root and nested hardware',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final model = await leanModelOf(_family(2, 3, 8, nested: nested),
          synthesizer: _synthesizer());
      checks.add(model, _binding(model),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Keep backend interpretations separate. Zero-length pattern runs exercise
  // family boundaries; wide runs must not freeze selector widths to the seed.
  test('no-default Case and symbolic CaseZ replay exact four-state regions',
      () async {
    final checks = LeanChecks();
    var disagreements = 0;
    var xAgreements = 0;
    for (final (high, low, w) in [
      (0, 1, 1),
      (1, 0, 1),
      (1, 1, 1),
      (3, 2, 8),
      (32, 33, 65)
    ]) {
      final s = high + low;
      final dut = _family(high, low, w, nested: true);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      final t = model.topName;
      final zero = LogicValue.ofInt(0, w);
      final ones = LogicValue.filled(w, LogicValue.one);
      final x = LogicValue.filled(w, LogicValue.x);
      final z = LogicValue.filled(w, LogicValue.z);
      final controls = [
        for (final values
            in fourStateAssignments({'subject': 1, 'p': 1, 'q': 1}))
          {
            for (final entry in values.entries)
              entry.key: LogicValue.filled(s, entry.value)
          },
        for (final subject in [
          [
            LogicValue.filled(high, LogicValue.one),
            LogicValue.filled(low, LogicValue.zero)
          ].concat(),
          [
            LogicValue.filled(high, LogicValue.zero),
            LogicValue.filled(low, LogicValue.one)
          ].concat(),
          LogicValue.ofIterable([
            for (var bit = 0; bit < s; bit++)
              if (bit.isEven) LogicValue.z else LogicValue.x
          ])
        ])
          {
            'subject': subject,
            'p': subject,
            'q': LogicValue.filled(s, LogicValue.x)
          }
      ];
      final stimulus = [
        for (final control in controls)
          for (final (a, b, prior) in [
            (zero, ones, z),
            (x, z, zero),
            (z, x, x),
            (ones, ones, ones)
          ])
            {...control, 'a': a, 'b': b, 'prior': prior}
      ];
      final rtl = systemVerilogFourState(dut, stimulus);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      String literal(LogicValue bits) => LeanSynthesizer.fourStateLiteral(bits);
      final rows = StringBuffer();
      for (final (j, input) in stimulus.indexed) {
        input.forEach(
            (port, value) => dut.input(port).srcConnection!.put(value));
        final values = ['subject', 'p', 'q', 'a', 'b', 'prior']
            .map((port) => literal(input[port]!))
            .join(', ');
        final rtlValues = <String>[];
        final rohdValues = <String>[];
        final agreements = <bool>[];
        for (final mode in _modes.entries) {
          final port = mode.key;
          final actualRtl = rtl[j][port]!;
          final actualRohd = dut.output(port).value;
          final same = actualRohd == actualRtl;
          if (!same) {
            disagreements++;
          }
          if (same && actualRtl == x) {
            xAgreements++;
          }
          rtlValues.add(literal(actualRtl));
          rohdValues.add(literal(actualRohd));
          agreements.add(same);
        }
        rows.writeln('($values, [${rtlValues.join(', ')}],'
            ' [${rohdValues.join(', ')}], [${agreements.join(', ')}]),');
      }
      const args = 'subject p q a b prior';
      final rtlTerms = <String>[];
      final rohdTerms = <String>[];
      final agreementTerms = <String>[];
      for (final mode in _modes.entries) {
        final (unique, priority, exact, _) = mode.value;
        final port = mode.key;
        final arms = '$t.${port}Arms (H := $high) (L := $low) $args';
        final selector = exact ? 'true' : 'subject.known';
        rtlTerms.add('y.$port');
        rohdTerms.add('Spec.CaseChain.rohdNoDefault'
            ' $unique $priority $selector ($arms) prior');
        agreementTerms.add('(Spec.CaseChain.noDefaultSafe'
            ' $unique $priority $selector ($arms) ||'
            ' decide (y.$port = LV.allX $w))');
      }
      checks.add(model, '''
${_binding(model)}
def replayRows : List (LV $s × LV $s × LV $s × LV $w × LV $w × LV $w ×
    List (LV $w) × List (LV $w) × List Bool) := [
$rows]
#guard replayRows.all fun (subject, p, q, a, b, prior, rtl, rohd, same) =>
  let y := $t (H := $high) (L := $low) $args
  decide ([${rtlTerms.join(', ')}] = rtl) &&
    decide ([${rohdTerms.join(', ')}] = rohd) &&
    decide ([${agreementTerms.join(', ')}] = same)
''', imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    expect(disagreements, greaterThan(0));
    expect(xAgreements, greaterThan(0));
    await checks.run();
  });

  // Written conditional cuts and sequential reference cuts compose without
  // dropping either invalid rails or previous clock/reset levels.
  test('four-state conditional contracts preserve arbitrary reset event runs',
      () async {
    final checks = LeanChecks();
    for (final asynchronous in [false, true]) {
      for (final activeLow in [false, true]) {
        final dut =
            _Parent(2, 3, 8, asynchronous: asynchronous, activeLow: activeLow);
        final hardware = await leanModelOf(dut, synthesizer: _synthesizer());
        final abstracted = await hardware.abstracted([
          LeanContract('ConditionalFamily',
              appliesTo: (module) => module is _Family,
              outputs: (_) => {
                    for (final port in _modes.keys)
                      port: 'Spec.CaseChain.rtl '
                          '(${_arms(port, subject: 'subject')}) '
                          'prior'
                  },
              imports: const ['Rohd.Spec.FourStateRegions'],
              opens: const ['Rohd'],
              specifications: const ['Rohd.Spec.CaseChain.rtl'],
              proof: 'simp [apply_ite LV.val, apply_ite LV.inv]'),
          LeanContract.reference('ResetEventStorage',
              appliesTo: (module) => module is _Storage,
              reference: (module) => _Storage(
                  Logic(),
                  Logic(),
                  Logic(),
                  Logic(width: module.input('data').width),
                  Logic(width: module.input('data').width),
                  asynchronous: asynchronous,
                  activeLow: activeLow,
                  reference: true),
              proof: 'simp <;> rfl')
        ]);
        expect(abstracted.opened, hasLength(2));
        expect(abstracted.contractObligations, hasLength(2));
        final closed = hardware.topName;
        final open = abstracted.topName;
        final correspondence = '${closed}_corresponds';
        final unfold = {
          ...hardware.unfoldNames,
          ...abstracted.unfoldNames,
          '$closed.stepIn',
          '$closed.cycleIn',
          '$open.stepIn',
          '$open.cycleIn',
          correspondence,
          for (final opening in abstracted.opened)
            if (opening.reference != null)
              '${hardware.definitionNameOf(opening.module)}_corresponds',
          'Spec.CaseChain.rtl',
          for (final model in [hardware, abstracted])
            for (final definition in model.definitions)
              if (definition.isSequential) '${definition.name}.init'
        }.join(', ');
        final fields =
            [for (final port in dut.inputs.keys) '$port := i.$port'].join(', ');
        checks.add(hardware, '''
${abstracted.linkCheck}
def mapEvent {H L W : Nat} (i : $closed.In H L W) : $open.In H L W :=
  { $fields }
theorem event_step {H L W : Nat} (s : $closed.State H L W) (i : $closed.In H L W) :
    $correspondence ($closed.stepIn s i) =
      $open.stepIn ($correspondence s) (mapEvent i) := by
  simp [mapEvent, $unfold, apply_ite LV.val, apply_ite LV.inv]
theorem initial_related {H L W : Nat} :
    $correspondence ($closed.init (H := H) (L := L) (W := W)) = $open.init := by
  simp [$unfold]
theorem event_run {H L W : Nat} (s : $closed.State H L W)
    (events : List ($closed.In H L W)) :
    $correspondence ($closed.runState s events) =
      events.foldl (fun state i => $open.stepIn state (mapEvent i)) ($correspondence s) :=
  Spec.runState_refines _ _ _ event_step s events
theorem registered_output {H L W : Nat} (s : $closed.State H L W) :
    ($closed.moore s).registered = ($open.moore ($correspondence s)).registered := by
  simp [$unfold]
theorem initialized_run {H L W : Nat} (events : List ($closed.In H L W)) :
    ($closed.moore ($closed.runState $closed.init events)).registered =
      ($open.moore (events.foldl (fun state i => $open.stepIn state (mapEvent i)) $open.init)).registered := by
  rw [registered_output, event_run, initial_related]
#kernel_checked ${closed}_is_$open
#kernel_checked event_step
#kernel_checked initial_related
#kernel_checked event_run
#kernel_checked registered_output
#kernel_checked initialized_run
''', others: [
          abstracted
        ], imports: const [
          'Rohd.Spec.FourStateRegions',
          'Rohd.Spec.Sequential'
        ]);
        for (final obligation in abstracted.contractObligations) {
          checks.add(
              obligation.model,
              '''
${obligation.body}
#kernel_checked ${obligation.model.topName}_meets_${obligation.contract.name}
''',
              others: obligation.others,
              imports: const ['Rohd.Spec.FourStateRegions']);
        }
        await Simulator.reset();
      }
    }
    await checks.run();
  });

  // A priority miss is not the preceding assignment in ROHD. Reject the
  // tempting unconditional RTL/ROHD contract rather than hiding its failure.
  test('four-state conditional contracts reject an unguarded prior-value cut',
      () async {
    final dut = _Parent(1, 1, 1, asynchronous: false, activeLow: false);
    final hardware = await leanModelOf(dut,
        synthesizer: LeanSynthesizer(fourState: true, eventDriven: true));
    final abstracted = await hardware.abstracted([
      LeanContract('FalsePrior',
          appliesTo: (module) => module is _Family,
          outputs: (_) => {for (final port in _modes.keys) port: 'prior'})
    ]);
    final result = await (LeanChecks()..addContractChecks(abstracted)).build();
    expect(result, isNotNull);
    expect(result!.exitCode, isNot(0));
    expect(result.output, contains('counterexample'));
  });

  // Schemas require four-state lowering and exact configured widths/rails.
  // Unused declarations and accidental non-bit runs are rejected explicitly.
  test(
      'symbolic CaseZ schemas reject invalid mode width rails and declarations',
      () async {
    for (final synth in [
      _synthesizer(wrong: true),
      _synthesizer(unused: true),
      LeanSynthesizer(
          parameterization: (module) =>
              module is _Family ? module.parameters() : null),
      LeanSynthesizer(
          fourState: true,
          parameterization: (module) {
            if (module is! _Family) {
              return null;
            }
            final parameters = module.parameters();
            return LeanParameterization(
                values: parameters.values,
                widths: parameters.widths,
                caseZPatterns: {
                  ...parameters.caseZPatterns,
                  module.patterns.first:
                      LeanCaseZPattern([(_h, LogicValue.one)])
                });
          })
    ]) {
      await expectLater(leanModelOf(_family(2, 3, 8), synthesizer: synth),
          throwsA(isA<LeanSynthesisException>()));
      await Simulator.reset();
    }
    expect(() => LeanCaseZPattern([]), throwsArgumentError);
    expect(() => LeanCaseZPattern([(_h, LogicValue.ofInt(0, 2))]),
        throwsArgumentError);
  });
}
