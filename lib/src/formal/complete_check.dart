// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// complete_check.dart
// Checking a finite obligation completely by the cheaper of enumeration and
// a Lean proof.
//
// 2026 November 28
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';
import 'dart:io';
import 'dart:math';

import 'package:rohd/src/exploration/cost_selector.dart';
import 'package:rohd/src/formal/lean_checks.dart';
import 'package:rohd/src/utilities/result_store.dart';
import 'package:test/test.dart';

/// A property of every case of a finite domain, with the ways there are to
/// check all of it: enumerating the cases, a Lean theorem, or either.
///
/// Both ways must establish the same property of the same hardware. What
/// only one of them shows, such as agreement with another simulator, is to
/// be checked apart from the obligation, whichever way is chosen.
class CompleteObligation {
  /// Names the obligation in what is reported, and in the record of how
  /// long its proof took.
  final String name;

  /// How many cases [check] enumerates, or null if it is not given.
  final BigInt? cases;

  /// Checks the case numbered [cases] - 1 or less, from zero, throwing if
  /// the property does not hold of it.
  final void Function(BigInt index)? check;

  /// Prepares the Lean checks that prove the property of every case. It is
  /// called only where Lean is installed.
  final FutureOr<LeanChecks> Function()? proof;

  /// Whether only a theorem will do, as for a premise of another proof.
  final bool requiresTheorem;

  /// An obligation named [name], checked by [check] on each of [cases], by
  /// [proof], or by whichever of the two costs less.
  CompleteObligation(this.name,
      {this.cases, this.check, this.proof, this.requiresTheorem = false}) {
    if ((cases == null) != (check == null) ||
        (check == null && proof == null) ||
        (cases != null && cases! <= BigInt.zero)) {
      throw ArgumentError('Expected a nonempty domain with its check, '
          'a proof, or both.');
    }
  }
}

/// What became of one [CompleteObligation]: the method chosen, or null if
/// none was available; whether it passed, or null if it was not checked
/// completely; why that method; what Lean said against a theorem; whether a
/// recorded proof was reused; and the measurements the choice was made on,
/// in microseconds for enumeration.
typedef CompleteOutcome = ({
  String name,
  ValidationMethod? method,
  bool? passed,
  String reason,
  String output,
  bool reused,
  BigInt? cases,
  BigInt? exhaustiveEstimate,
  Duration? proofEstimate,
  Duration time,
});

/// The record of how long the theorems of an obligation took to prepare
/// and to prove. It decides only which complete method is tried.
ResultStore get _proofCosts => ResultStore('lean-cost');

/// The microseconds recorded under [key], if any.
int? _recordedCost(String key) =>
    int.tryParse(_proofCosts.lookup(key)?.output ?? '');

/// What names the record of preparing the theorems of the obligation
/// [name], as its name alone does that of proving them.
String _preparing(String name) => '$name (preparing)';

/// Both ends of a domain of [cases] and [count] - 2 cases between.
List<BigInt> _sample(BigInt cases, int count, Random random) {
  BigInt between() {
    var value = BigInt.zero;
    for (var bits = 0; bits < cases.bitLength; bits += 30) {
      value = (value << 30) | BigInt.from(random.nextInt(1 << 30));
    }
    return value % cases;
  }

  return [
    BigInt.zero,
    cases - BigInt.one,
    for (var index = 2; index < count; index++) between(),
  ];
}

/// Checks each of [obligations] completely by the method expected to cost
/// less, and gives what became of each, in order.
///
/// Enumeration is costed from the time [sampleCases] of its cases take, or
/// from one case if that already puts it a thousand times over [budget],
/// and is available if all of them would take no longer than [budget]. A proof
/// that is recorded as made costs nothing more. One that is not is costed at
/// what it took when last made, or at [unmeasuredProof] if it never was,
/// and is available where Lean is installed. Of two that cost the same,
/// enumeration is chosen, since it does not depend on Lean. Whether a proof
/// is recorded is known only once it is prepared, so where enumeration is
/// expected to cost no more than preparing it did when last prepared, the
/// cases are enumerated and the proof is not looked at.
///
/// Three things are not a matter of cost. An obligation that
/// [CompleteObligation.requiresTheorem] is proved. With `ROHD_REQUIRE_LEAN=1`
/// every theorem given is proved or reused, and Lean being absent is an
/// error. A theorem that is looked at and is recorded as rejected is
/// reported as rejected, whatever enumeration would find.
///
/// A case that fails throws what its check throws. A theorem that Lean
/// rejects has `passed` false, and is not then enumerated instead. An
/// obligation with no method available has no `method`, and nothing is
/// claimed of it. With [limit], a method that takes longer is stopped and
/// the obligation is likewise left unchecked; the theorems are then made
/// one at a time and not together, which takes longer.
Future<List<CompleteOutcome>> checkCompletely(
  Iterable<CompleteObligation> obligations, {
  Duration budget = const Duration(seconds: 20),
  Duration unmeasuredProof = const Duration(seconds: 3),
  int sampleCases = 32,
  Duration? limit,
}) async {
  if (sampleCases < 2) {
    throw ArgumentError('Expected a sample of at least two cases.');
  }
  final lean = findLake() != null;
  final required = Platform.environment['ROHD_REQUIRE_LEAN'] == '1';
  if (!lean && required) {
    throw StateError('Lean (lake) executable not found.');
  }
  final random = Random(923);
  final outcomes = <Future<CompleteOutcome>>[];
  // The proofs to make, which Lean is quickest to make together, and where
  // the checks of each obligation are among them.
  final together = LeanChecks();
  final waiting =
      <({Completer<List<LeanOutcome>> made, int from, int count})>[];
  for (final obligation in obligations) {
    final cases = obligation.cases;
    final check = obligation.check;
    final enumeration = Stopwatch()..start();
    // Null if the cases cannot be enumerated, and zero if the sample was
    // all of them.
    BigInt? estimate;
    if (cases != null && check != null) {
      if (cases <= BigInt.from(sampleCases)) {
        for (var index = BigInt.zero; index < cases; index += BigInt.one) {
          check(index);
        }
        estimate = BigInt.zero;
      } else {
        // One case is enough to tell a domain far beyond the budget.
        final first = Stopwatch()..start();
        check(BigInt.zero);
        estimate = estimateExhaustiveMicroseconds(
            cases: cases, sampleCases: 1, sampleTime: first.elapsed);
        if (estimate <= BigInt.from(1000 * budget.inMicroseconds)) {
          // Made twice, since code is slower the first time it runs.
          final sample = _sample(cases, sampleCases, random)..forEach(check);
          final timed = Stopwatch()..start();
          sample.forEach(check);
          estimate = estimateExhaustiveMicroseconds(
              cases: cases,
              sampleCases: sample.length,
              sampleTime: timed.elapsed);
        }
      }
    }
    enumeration.stop();

    // Whether a proof is recorded is known only from its text, so a proof
    // that took longer to prepare than every case would take to check is
    // not looked at, unless it must be.
    final prepared = _recordedCost(_preparing(obligation.name));
    final spared = !required &&
        !obligation.requiresTheorem &&
        estimate != null &&
        prepared != null &&
        estimate <= BigInt.from(prepared);
    LeanChecks? checks;
    if (lean && !spared && obligation.proof != null) {
      final preparation = Stopwatch()..start();
      checks = await obligation.proof!();
      final took = preparation.elapsedMicroseconds;
      // Kept as it is while it is right to within a factor of two.
      if (prepared == null || took > 2 * prepared || 2 * took < prepared) {
        _proofCosts.record(_preparing(obligation.name), output: '$took');
      }
    }
    final recorded = checks?.recorded;
    final rejected = recorded?.contains(false) ?? false;
    final current = recorded?.every((passed) => passed ?? false) ?? false;
    final measured = _recordedCost(obligation.name);
    final proofEstimate = recorded == null
        ? (spared ? Duration(microseconds: prepared) : null)
        : current
            ? Duration.zero
            : measured == null
                ? unmeasuredProof
                : Duration(microseconds: measured);
    final method = recorded != null && (required || rejected)
        ? ValidationMethod.proof
        : selectValidationMethod(
            budget: budget,
            exhaustiveMicroseconds: estimate,
            // A proof is attempted however long it is expected to take.
            proofCost: recorded == null
                ? null
                : proofEstimate! < budget
                    ? proofEstimate
                    : budget,
            requiresTheorem: obligation.requiresTheorem);
    final reason = switch (method) {
      ValidationMethod.proof when rejected =>
        'Lean rejected this theorem before, which enumeration cannot set '
            'aside.',
      ValidationMethod.proof when required =>
        'Lean is required, so the theorem is checked.',
      ValidationMethod.proof when obligation.requiresTheorem =>
        'Only a theorem will do.',
      ValidationMethod.proof when current => 'The proof is recorded.',
      ValidationMethod.proof
          when estimate == null ||
              estimate > BigInt.from(budget.inMicroseconds) =>
        'Enumeration does not fit the budget.',
      ValidationMethod.proof =>
        'A proof is expected to cost less than enumeration.',
      ValidationMethod.exhaustive when spared =>
        'Enumeration is expected to cost no more than preparing a proof.',
      ValidationMethod.exhaustive when recorded == null =>
        'Enumeration fits the budget and there is no theorem to check.',
      ValidationMethod.exhaustive =>
        'Enumeration is expected to cost no more than a proof.',
      null when !lean && obligation.proof != null =>
        'Lean is not installed, and enumeration is not available within '
            'the budget.',
      null => 'No complete check is available within the budget.',
    };
    CompleteOutcome outcome(
            {required bool? passed,
            required Duration time,
            String output = '',
            bool reused = false}) =>
        (
          name: obligation.name,
          method: method,
          passed: passed,
          reason: reason,
          output: output,
          reused: reused,
          cases: cases,
          exhaustiveEstimate: estimate,
          proofEstimate: proofEstimate,
          time: time,
        );

    switch (method) {
      case null:
        outcomes.add(Future.value(outcome(passed: null, time: Duration.zero)));
      case ValidationMethod.exhaustive:
        // Nothing is left to do if the sample was every case.
        var index = estimate == BigInt.zero ? cases! : BigInt.zero;
        enumeration.start();
        while (
            index < cases! && (limit == null || enumeration.elapsed <= limit)) {
          check!(index);
          index += BigInt.one;
        }
        final finished = index == cases;
        outcomes.add(Future.value(outcome(
            passed: finished ? true : null,
            time: enumeration.elapsed,
            output: finished
                ? ''
                : 'Enumeration had not finished within '
                    '${limit!.inMicroseconds} microseconds.')));
      case ValidationMethod.proof when current:
        outcomes.add(Future.value(
            outcome(passed: true, time: Duration.zero, reused: true)));
      case ValidationMethod.proof:
        final Future<List<LeanOutcome>> proving;
        if (limit == null) {
          final later = Completer<List<LeanOutcome>>();
          waiting
              .add((made: later, from: together.length, count: checks!.length));
          together.addAll(checks);
          proving = later.future;
        } else {
          // By itself, so that it can be stopped.
          proving = checks!.each(limit: limit, recordRejections: false);
        }
        outcomes.add(proving.then((made) {
          final time = made.fold(Duration.zero, (sum, each) => sum + each.time);
          final passed = made.any((each) => each.passed == false)
              ? false
              : made.every((each) => each.passed ?? false)
                  ? true
                  : null;
          // What the whole proof costs is known only if all of it was made.
          if ((passed ?? false) && made.every((each) => !each.reused)) {
            _proofCosts.record(obligation.name,
                output: '${time.inMicroseconds}');
          }
          return outcome(
              passed: passed,
              time: time,
              reused: made.every((each) => each.reused),
              output: [
                for (final each in made)
                  if (each.passed != true) '${each.name}: ${each.output}'
              ].join('\n'));
        }));
    }
  }
  if (waiting.isNotEmpty) {
    await together.build();
    for (final each in waiting) {
      each.made.complete(
          together.outcomes.sublist(each.from, each.from + each.count));
    }
  }
  final made = await Future.wait(outcomes);
  return made;
}

/// Checks each of [obligations] completely by the cheaper method, as
/// [checkCompletely] does, in a test: a rejected theorem fails it, and so
/// does an obligation left unchecked, unless that is for want of Lean, when
/// the test is skipped after what could be enumerated has been.
///
/// When Lean is missing and `ROHD_REQUIRE_LEAN=1`, the test fails.
Future<List<CompleteOutcome>> expectCompleteChecks(
  Iterable<CompleteObligation> obligations, {
  Duration budget = const Duration(seconds: 20),
  Duration unmeasuredProof = const Duration(seconds: 3),
  int sampleCases = 32,
}) async {
  final lean = findLake() != null;
  if (!lean && Platform.environment['ROHD_REQUIRE_LEAN'] == '1') {
    fail('Lean (lake) executable not found.');
  }
  final outcomes = await checkCompletely(obligations,
      budget: budget,
      unmeasuredProof: unmeasuredProof,
      sampleCases: sampleCases);
  final rejected = [
    for (final outcome in outcomes)
      if (outcome.passed == false) outcome.output
  ];
  if (rejected.isNotEmpty) {
    fail(rejected.join('\n'));
  }
  final unchecked = [
    for (final outcome in outcomes)
      if (outcome.passed == null) '${outcome.name}: ${outcome.reason}'
  ];
  if (unchecked.isNotEmpty) {
    final reason = '${unchecked.length} of ${outcomes.length} obligations '
        'were not checked completely.\n${unchecked.join('\n')}';
    if (lean) {
      fail(reason);
    }
    markTestSkipped(reason);
  }
  return outcomes;
}
