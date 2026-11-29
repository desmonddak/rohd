// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// cost_selector.dart
// Selecting an affordable complete validation method.
//
// 2026 November 28
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

/// A complete way to check a validation obligation.
enum ValidationMethod {
  /// Enumerate the entire finite domain against its reference behavior.
  exhaustive,

  /// Prove the entire obligation in Lean or reuse a current proof.
  proof,
}

/// Estimates the time to exhaust [cases] from measured [sampleCases].
///
/// The result is in microseconds, using unbounded integers so that a very
/// large domain cannot overflow into an affordable estimate. The sample
/// should measure the same work per case as the proposed exhaustive check.
BigInt estimateExhaustiveMicroseconds({
  required BigInt cases,
  required int sampleCases,
  required Duration sampleTime,
}) {
  final samples = BigInt.from(sampleCases);
  if (sampleCases <= 0 || samples > cases || sampleTime.isNegative) {
    throw ArgumentError('Expected a nonempty sample within the domain '
        'and a nonnegative elapsed time.');
  }
  final measured = BigInt.from(
      sampleTime.inMicroseconds == 0 ? 1 : sampleTime.inMicroseconds);
  return (cases * measured + samples - BigInt.one) ~/ samples;
}

/// Chooses the cheapest complete method within [budget], or none.
///
/// Supply a cost only for a method that is available and covers the same
/// property and domain. Set [requiresTheorem] when the evidence must be a
/// theorem, such as a premise of another proof. When both costs are equal,
/// prefer the exhaustive check, which does not depend on Lean.
ValidationMethod? selectValidationMethod({
  required Duration budget,
  BigInt? exhaustiveMicroseconds,
  Duration? proofCost,
  bool requiresTheorem = false,
}) {
  if (budget.isNegative ||
      (exhaustiveMicroseconds?.isNegative ?? false) ||
      (proofCost?.isNegative ?? false)) {
    throw ArgumentError('Validation costs and budget must be nonnegative.');
  }
  final proof = proofCost != null && proofCost <= budget
      ? BigInt.from(proofCost.inMicroseconds)
      : null;
  final exhaustive = requiresTheorem ||
          exhaustiveMicroseconds == null ||
          exhaustiveMicroseconds > BigInt.from(budget.inMicroseconds)
      ? null
      : exhaustiveMicroseconds;
  if (exhaustive != null && (proof == null || exhaustive <= proof)) {
    return ValidationMethod.exhaustive;
  }
  return proof == null ? null : ValidationMethod.proof;
}
