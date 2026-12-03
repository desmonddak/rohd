// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_four_state_case_test.dart
// Symbolic Case/CaseZ first-match, definedness and poisoning regions.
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
const _s = LeanWidthExpr.parameter('S');
const _plainArms = '[⟨LV.same s p, p.known, a⟩, ⟨LV.same s q, q.known, b⟩]';
const _exactArms = '[⟨LV.same s p, true, a⟩, ⟨LV.same s q, true, b⟩]';
const _maskedArms = '[⟨LV.matchZ zsel ⟨3#2, 1#2⟩,'
    ' Spec.caseZAdmissible ⟨3#2, 1#2⟩, a⟩,'
    ' ⟨LV.matchZ zsel ⟨3#2, 2#2⟩,'
    ' Spec.caseZAdmissible ⟨3#2, 2#2⟩, b⟩]';
const _uniquePorts = {'uniquePlain', 'uniqueExact', 'uniqueMasked'};
const _arms = {
  'plain': _plainArms,
  'exact': _exactArms,
  'masked': _maskedArms,
  'badWildcard': '[⟨LV.matchZ zsel (LV.allX 2),'
      ' Spec.caseZAdmissible (LV.allX 2), a⟩,'
      ' ⟨LV.matchZ zsel ⟨3#2, 3#2⟩,'
      ' Spec.caseZAdmissible ⟨3#2, 3#2⟩, b⟩]',
  'uniquePlain': _plainArms,
  'uniqueExact': _exactArms,
  'uniqueMasked': _maskedArms,
};
const _selectorSafe = {
  'plain': 's.known',
  'exact': 'true',
  'masked': 'zsel.known',
  'badWildcard': 'zsel.known',
  'uniquePlain': 's.known',
  'uniqueExact': 'true',
  'uniqueMasked': 'zsel.known',
};

class _CaseRegions extends Module {
  late final _CaseRegions? child;

  _CaseRegions(
      Logic s, Logic p, Logic q, Logic zsel, Logic a, Logic b, Logic fallback,
      {bool nested = false})
      : super(
            definitionName: 'CaseRegions_W${a.width}_S${s.width}'
                '${nested ? 'Harness' : ''}') {
    s = addInput('s', s, width: s.width);
    p = addInput('p', p, width: p.width);
    q = addInput('q', q, width: q.width);
    zsel = addInput('zsel', zsel, width: 2);
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    fallback = addInput('fallback', fallback, width: fallback.width);
    if (nested) {
      child = _CaseRegions(s, p, q, zsel, a, b, fallback);
      for (final port in child!.outputs.entries) {
        addOutput(port.key, width: port.value.width) <= port.value;
      }
    } else {
      child = null;
      final plain = addOutput('plain', width: a.width);
      final exact = addOutput('exact', width: a.width);
      final masked = addOutput('masked', width: a.width);
      final badWildcard = addOutput('badWildcard', width: a.width);
      final uniquePlain = addOutput('uniquePlain', width: a.width);
      final uniqueExact = addOutput('uniqueExact', width: a.width);
      final uniqueMasked = addOutput('uniqueMasked', width: a.width);
      Combinational([
        Case(s, [
          CaseItem(p, [plain < a]),
          CaseItem(q, [plain < b]),
        ], defaultItem: [
          plain < fallback
        ]),
        Case(
            s,
            [
              CaseItem(p, [exact < a]),
              CaseItem(q, [exact < b]),
            ],
            exactMatch: true,
            defaultItem: [exact < fallback]),
        CaseZ(zsel, [
          CaseItem(Const(LogicValue.ofString('1z')), [masked < a]),
          CaseItem(Const(LogicValue.ofString('z1')), [masked < b]),
        ], defaultItem: [
          masked < fallback
        ]),
        CaseZ(zsel, [
          CaseItem(Const(LogicValue.ofString('xx')), [badWildcard < a]),
          CaseItem(Const(LogicValue.ofString('zz')), [badWildcard < b]),
        ], defaultItem: [
          badWildcard < fallback
        ]),
        Case(
            s,
            [
              CaseItem(p, [uniquePlain < a]),
              CaseItem(q, [uniquePlain < b]),
            ],
            conditionalType: ConditionalType.unique,
            defaultItem: [uniquePlain < fallback]),
        Case(
            s,
            [
              CaseItem(p, [uniqueExact < a]),
              CaseItem(q, [uniqueExact < b]),
            ],
            exactMatch: true,
            conditionalType: ConditionalType.unique,
            defaultItem: [uniqueExact < fallback]),
        CaseZ(
            zsel,
            [
              CaseItem(Const(LogicValue.ofString('1z')), [uniqueMasked < a]),
              CaseItem(Const(LogicValue.ofString('z1')), [uniqueMasked < b]),
            ],
            conditionalType: ConditionalType.unique,
            defaultItem: [uniqueMasked < fallback]),
      ]);
    }
  }

  LeanParameterization parameters() => LeanParameterization(values: {
        'W': input('a').width,
        'S': input('s').width,
      }, widths: {
        input('s'): _s,
        input('p'): _s,
        input('q'): _s,
        input('a'): _w,
        input('b'): _w,
        input('fallback'): _w,
      }, children: {
        if (child != null) child!: {'W': _w, 'S': _s}
      });
}

LeanSynthesizer _synthesizer() => LeanSynthesizer(
    fourState: true,
    parameterization: (m) => m is _CaseRegions ? m.parameters() : null);

String _binding(LeanModel model) {
  final t = model.topName;
  final regions = model.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  const inputs = '(s p q : LV S) (zsel : LV 2) (a b fallback : LV W)';
  const args = 's p q zsel a b fallback';
  final buf = StringBuffer('''
theorem ${t}_region {W S : Nat} : $t.Valid W S ↔ 0 < W ∧ 0 < S := by
  simp only [$regions] <;> omega
''');
  for (final port in _arms.keys) {
    final arms = '$t.${port}Arms $args';
    final safe = _selectorSafe[port]!;
    final unique = _uniquePorts.contains(port);
    final evaluator = unique ? 'rohdUnique' : 'rohd';
    final predicate = unique ? 'scanSafe false' : 'safePrefix';
    final prefix = unique ? 'unique_' : '';
    buf.writeln('''
def $t.${port}Arms {W S : Nat} $inputs : List (Spec.CaseChain.Arm W) :=
  ${_arms[port]}

theorem ${t}_${port}_binding {W S : Nat} $inputs :
    ($t $args).$port = Spec.CaseChain.rtl ($arms) fallback := by
  simp [${model.definitionNames.join(', ')}, $t.${port}Arms,
    Spec.CaseChain.rtl, LV.allX]

theorem ${t}_${port}_agreement {W S : Nat} $inputs :
    ($t $args).$port = Spec.CaseChain.$evaluator ($safe) ($arms) fallback ↔
      (($safe) && Spec.CaseChain.$predicate ($arms)) = true ∨
      ($t $args).$port = LV.allX W := by
  rw [${t}_${port}_binding]
  exact Spec.CaseChain.${prefix}agrees_iff _ _ _

theorem ${t}_${port}_defined {W S : Nat} (h : $t.Valid W S) $inputs :
    (Spec.CaseChain.$evaluator ($safe) ($arms) fallback).known = true ↔
      (($safe) && Spec.CaseChain.$predicate ($arms)) = true ∧
      (($t $args).$port).known = true := by
  rw [${t}_${port}_binding]
  exact Spec.CaseChain.${prefix}defined_iff (${t}_region.mp h).1 _ _ _

#kernel_checked ${t}_${port}_binding
#kernel_checked ${t}_${port}_agreement
#kernel_checked ${t}_${port}_defined
''');
  }
  buf.writeln('''
theorem ${t}_unreached_pattern {W S : Nat} $inputs
    (hs : s.known = true) (hp : p.known = true) (hm : LV.same s p = true) :
    ($t $args).plain = a ∧
    Spec.CaseChain.rohd s.known ($t.plainArms $args) fallback = a := by
  rw [${t}_plain_binding]
  simp [$t.plainArms, Spec.CaseChain.rtl, Spec.CaseChain.rohd,
    Spec.CaseChain.rohdItems, hs, hp, hm]

theorem ${t}_exact_agrees {W S : Nat} $inputs :
    ($t $args).exact =
      Spec.CaseChain.rohd true ($t.exactArms $args) fallback := by
  rw [${t}_exact_agreement]
  simp [$t.exactArms, Spec.CaseChain.safePrefix]

theorem ${t}_unique_late_invalid {W S : Nat} $inputs
    (hs : s.known = true) (hp : p.known = true)
    (hm : LV.same s p = true) (hq : q.known = false) :
    ($t $args).uniquePlain = a ∧
    Spec.CaseChain.rohdUnique s.known ($t.uniquePlainArms $args) fallback = LV.allX W := by
  rw [${t}_uniquePlain_binding]
  simp [$t.uniquePlainArms, Spec.CaseChain.rtl, Spec.CaseChain.rohdUnique,
    Spec.CaseChain.uniqueScan, hs, hp, hm, hq]

#kernel_checked ${t}_region
#kernel_checked ${t}_unreached_pattern
#kernel_checked ${t}_exact_agrees
#kernel_checked ${t}_unique_late_invalid
#kernel_checked Spec.caseZ_known_match
#kernel_checked Spec.caseZ_admissible_bits
#kernel_checked Spec.CaseChain.poison_refinement
#kernel_checked Spec.CaseChain.first_match
#kernel_checked Spec.CaseChain.regions
#kernel_checked Spec.CaseChain.scanSafe_count
#kernel_checked Spec.CaseChain.unique_safe_iff
#kernel_checked Spec.CaseChain.unique_poison_refinement
#kernel_checked Spec.CaseChain.unique_ambiguous
#kernel_checked Spec.CaseChain.unique_default
#kernel_checked Spec.CaseChain.match_count_regions
''');
  return buf.toString();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // First-match/unique selectors and payloads have independent symbolic widths.
  // CaseZ has symbolic payloads but deliberately concrete mixed-Z patterns.
  test('symbolic first-match and unique Case regions bind nested hardware',
      () async {
    final checks = LeanChecks();
    for (final nested in [false, true]) {
      final model = await leanModelOf(
          _CaseRegions(
              Logic(width: 3),
              Logic(width: 3),
              Logic(width: 3),
              Logic(width: 2),
              Logic(width: 8),
              Logic(width: 8),
              Logic(width: 8),
              nested: nested),
          synthesizer: _synthesizer());
      checks.add(model, _binding(model),
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    await checks.run();
  });

  // Vary selector/pattern states independently, including duplicate matches,
  // unreachable invalid patterns and overlapping wildcard patterns. Unique
  // checking still examines later patterns. Keep raw backend outputs separate.
  test('Case replay checks first-match, unique and poison regions', () async {
    final checks = LeanChecks();
    var knownAgreements = 0;
    var xAgreements = 0;
    var differences = 0;
    var unreachedPatterns = 0;
    var lateInvalids = 0;
    var ambiguities = 0;
    var uniqueDefaults = 0;
    final zValues = fourStateAssignments({'zsel': 2})
        .map((values) => values['zsel']!)
        .toList();
    for (final (w, s) in [(1, 1), (8, 2), (65, 65)]) {
      final dut = _CaseRegions(
          Logic(width: s),
          Logic(width: s),
          Logic(width: s),
          Logic(width: 2),
          Logic(width: w),
          Logic(width: w),
          Logic(width: w),
          nested: true);
      final model = await leanModelOf(dut, synthesizer: _synthesizer());
      final t = model.topName;
      final zero = LogicValue.filled(w, LogicValue.zero);
      final one = LogicValue.filled(w, LogicValue.one);
      final x = LogicValue.filled(w, LogicValue.x);
      final z = LogicValue.filled(w, LogicValue.z);
      final partial = LogicValue.ofIterable([
        for (var bit = 0; bit < w - 1; bit++)
          if (bit.isEven) LogicValue.z else LogicValue.x,
        LogicValue.one
      ]);
      final uniformControls =
          fourStateAssignments({'s': 1, 'p': 1, 'q': 1}).toList();
      final controls = [
        for (final values in uniformControls)
          {
            for (final entry in values.entries)
              entry.key: LogicValue.filled(s, entry.value)
          },
        if (s > 1)
          {
            's': LogicValue.ofBigInt(BigInt.one << (s - 1), s),
            'p': LogicValue.ofInt(0, s),
            'q': LogicValue.ofBigInt(BigInt.one << (s - 1), s),
          },
        if (s > 1)
          {
            's': LogicValue.filled(s, LogicValue.zero),
            'p': LogicValue.ofIterable([
              for (var i = 0; i < s - 1; i++) LogicValue.zero,
              LogicValue.x
            ]),
            'q': LogicValue.filled(s, LogicValue.zero),
          },
      ];
      final payloads = [
        (zero, one, x),
        (one, zero, z),
        (x, z, one),
        (z, x, zero),
        (one, one, one),
        (partial, z, partial),
      ];
      final stimulus = <Map<String, LogicValue>>[];
      for (final (index, control) in controls.indexed) {
        final selector = control['s']!;
        final p = control['p']!;
        final q = control['q']!;
        final duplicateOrLateInvalid =
            selector == p && (selector == q || !q.isValid);
        final defaulted = selector.isValid &&
            p.isValid &&
            q.isValid &&
            selector != p &&
            selector != q;
        // Retain every control tuple; expand payloads at the ambiguity,
        // late-invalid, default and partial-selector boundaries.
        final selectedPayloads = duplicateOrLateInvalid ||
                defaulted ||
                index >= uniformControls.length
            ? payloads
            : [payloads[index % payloads.length]];
        for (final (a, b, fallback) in selectedPayloads) {
          stimulus.add({
            ...control,
            'zsel': zValues[index % zValues.length],
            'a': a,
            'b': b,
            'fallback': fallback
          });
        }
      }
      final rtl = systemVerilogFourState(dut, stimulus);
      if (rtl == null) {
        markTestSkipped('Icarus Verilog (iverilog) not found.');
        return;
      }
      final guards = StringBuffer();
      String literal(LogicValue value) =>
          LeanSynthesizer.fourStateLiteral(value);
      for (final (j, inputs) in stimulus.indexed) {
        inputs.forEach(
            (name, value) => dut.input(name).srcConnection!.put(value));
        final selector = inputs['s']!;
        final p = inputs['p']!;
        final q = inputs['q']!;
        final safe = {
          'plain':
              selector.isValid && p.isValid && (selector == p || q.isValid),
          'exact': true,
          'masked': inputs['zsel']!.isValid,
          'badWildcard': false,
          'uniquePlain': selector.isValid &&
              p.isValid &&
              q.isValid &&
              !(selector == p && selector == q),
          'uniqueExact': !(selector == p && selector == q),
          'uniqueMasked':
              inputs['zsel']!.isValid && inputs['zsel']!.toInt() != 3,
        };
        if (safe['plain']! && !q.isValid) {
          unreachedPatterns++;
          if (inputs['a'] != x) {
            expect(dut.output('uniquePlain').value, x);
            expect(dut.output('plain').value, inputs['a']);
            lateInvalids++;
          }
        }
        if (selector.isValid && p.isValid && q.isValid) {
          if (selector == p && selector == q) {
            ambiguities++;
          } else if (selector != p && selector != q) {
            uniqueDefaults++;
          }
        }
        final args = ['s', 'p', 'q', 'zsel', 'a', 'b', 'fallback']
            .map((name) => literal(inputs[name]!))
            .join(' ');
        for (final port in _arms.keys) {
          final actualRtl = rtl[j][port]!;
          final actualRohd = dut.output(port).value;
          final same = safe[port]! || actualRtl == x;
          expect(actualRohd == actualRtl, same,
              reason: 'W=$w S=$s case $j $port exact agreement region.');
          if (safe[port]!) {
            knownAgreements++;
          } else if (same) {
            xAgreements++;
          } else {
            differences++;
          }
          final selectorSafe = switch (port) {
            'plain' || 'uniquePlain' => '(${literal(selector)}).known',
            'exact' || 'uniqueExact' => 'true',
            _ => '(${literal(inputs['zsel']!)}).known'
          };
          final arms = '$t.${port}Arms $args';
          final unique = _uniquePorts.contains(port);
          final evaluator = unique ? 'rohdUnique' : 'rohd';
          final predicate = unique ? 'scanSafe false' : 'safePrefix';
          guards
            ..writeln('#guard ($t $args).$port = ${literal(actualRtl)}')
            ..writeln('#guard Spec.CaseChain.$evaluator ($selectorSafe) ($arms)'
                ' ${literal(inputs['fallback']!)} = ${literal(actualRohd)}')
            ..writeln('#guard (($selectorSafe) &&'
                ' Spec.CaseChain.$predicate ($arms)) = ${safe[port]}');
        }
      }
      checks.add(model, '${_binding(model)}\n$guards',
          imports: const ['Rohd.Spec.FourStateRegions']);
      await Simulator.reset();
    }
    expect(knownAgreements, greaterThan(0));
    expect(xAgreements, greaterThan(0));
    expect(differences, greaterThan(0));
    expect(unreachedPatterns, greaterThan(0));
    expect(lateInvalids, greaterThan(0));
    expect(ambiguities, greaterThan(0));
    expect(uniqueDefaults, greaterThan(0));
    await checks.run();
  });

  // Reject each false statement separately, so a failure in one cannot mask
  // accidental acceptance of another.
  test('false Case wildcard, priority and unique claims are rejected',
      () async {
    final model = await leanModelOf(
        _CaseRegions(Logic(), Logic(), Logic(), Logic(width: 2), Logic(),
            Logic(), Logic()),
        synthesizer: _synthesizer());
    final claims = [
      '''
theorem false_subject_z :
    Spec.caseZItemMatch (⟨3#2, 3#2⟩ : LV 2) (LV.ofBV 0#2) =
      LV.matchZ ⟨3#2, 3#2⟩ (LV.ofBV 0#2) := by
  simp [Spec.caseZItemMatch, LV.matchZ, LV.ofBV]
''',
      '''
theorem false_last_match :
    Spec.CaseChain.rtl
      [⟨true, true, LV.ofBV 0#1⟩, ⟨true, true, LV.ofBV 1#1⟩]
      (LV.allX 1) = LV.ofBV 1#1 := by
  simp [Spec.CaseChain.rtl, LV.ofBV, LV.ext_iff]
''',
      '''
theorem false_known_selector :
    Spec.CaseChain.rohd true [⟨false, false, LV.ofBV 0#1⟩]
      (LV.ofBV 1#1) = LV.ofBV 1#1 := by
  simp [Spec.CaseChain.rohd, Spec.CaseChain.rohdItems, LV.allX, LV.ofBV, LV.ext_iff]
''',
      '''
theorem false_unique_identical :
    Spec.CaseChain.rohdUnique true
      [⟨true, true, LV.ofBV 1#1⟩, ⟨true, true, LV.ofBV 1#1⟩]
      (LV.ofBV 0#1) = LV.ofBV 1#1 := by
  simp [Spec.CaseChain.rohdUnique, Spec.CaseChain.uniqueScan, LV.allX, LV.ofBV, LV.ext_iff]
''',
      '''
theorem false_unique_ignore_later_invalid :
    Spec.CaseChain.rohdUnique true
      [⟨true, true, LV.ofBV 1#1⟩, ⟨false, false, LV.ofBV 0#1⟩]
      (LV.ofBV 0#1) = LV.ofBV 1#1 := by
  simp [Spec.CaseChain.rohdUnique, Spec.CaseChain.uniqueScan, LV.allX, LV.ofBV, LV.ext_iff]
'''
    ];
    for (final claim in claims) {
      final result = await (LeanChecks()
            ..add(model, claim, imports: const ['Rohd.Spec.FourStateRegions']))
          .build();
      expect(result, isNotNull);
      expect(result!.exitCode, isNot(0));
      expect(result.output, isNot(contains('Unknown identifier')));
      expect(result.output, isNot(contains('type mismatch')));
      expect(result.output,
          anyOf(contains('unsolved goals'), contains('evaluated to false')));
    }
  });
}
