// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// cost_selector_test.dart
// Coverage and budget decisions for validation methods.
//
// 2026 November 28
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/src/exploration/cost_selector.dart';
import 'package:test/test.dart';

void main() {
  const budget = Duration(seconds: 1);

  test('the preferred method changes when a current proof is cheap', () {
    final exhaustive = estimateExhaustiveMicroseconds(
        cases: BigInt.from(512),
        sampleCases: 32,
        sampleTime: const Duration(microseconds: 400));
    expect(
        selectValidationMethod(
            budget: budget,
            exhaustiveMicroseconds: exhaustive,
            proofCost: const Duration(milliseconds: 100)),
        ValidationMethod.exhaustive);
    expect(
        selectValidationMethod(
            budget: budget,
            exhaustiveMicroseconds: exhaustive,
            proofCost: const Duration(milliseconds: 1)),
        ValidationMethod.proof);
  });

  test('an enormous domain is not affordable even with a very fast sample', () {
    final exhaustive = estimateExhaustiveMicroseconds(
        cases: BigInt.one << 129,
        sampleCases: 32,
        sampleTime: const Duration(microseconds: 1));
    expect(
        selectValidationMethod(
            budget: budget,
            exhaustiveMicroseconds: exhaustive,
            proofCost: budget),
        ValidationMethod.proof);
    expect(
        selectValidationMethod(
            budget: budget, exhaustiveMicroseconds: exhaustive),
        isNull);
  });

  test('exhaustive evidence cannot supply a required theorem', () {
    expect(
        selectValidationMethod(
            budget: budget,
            exhaustiveMicroseconds: BigInt.one,
            proofCost: budget,
            requiresTheorem: true),
        ValidationMethod.proof);
    expect(
        selectValidationMethod(
            budget: budget,
            exhaustiveMicroseconds: BigInt.one,
            proofCost: const Duration(seconds: 2),
            requiresTheorem: true),
        isNull);
  });
}
