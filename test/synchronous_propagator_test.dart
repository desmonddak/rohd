// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// synchronous_propagator_test.dart
// Tests for synchronous propagation utilities.
//
// 2026 August 5
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/src/utilities/synchronous_propagator.dart';
import 'package:test/test.dart';

void main() {
  group('SynchronousPropagator', () {
    test('reports active emission and rejects reentrant adds when configured',
        () {
      final propagator = SynchronousPropagator<int>()..throwOnReentrance = true;
      final seen = <int>[];

      propagator.emitter.listen((value) {
        seen.add(value);
        expect(propagator.emitter.isEmitting, isTrue);
        expect(() => propagator.add(value + 1), throwsException);
      });

      expect(propagator.emitter.isEmitting, isFalse);
      propagator.add(1);
      expect(propagator.emitter.isEmitting, isFalse);
      expect(seen, [1]);
    });

    test('can adopt listeners and cancel subscriptions idempotently', () {
      final first = SynchronousPropagator<int>();
      final second = SynchronousPropagator<int>();
      final seen = <int>[];

      final subscription = second.emitter.listen(seen.add);
      first.emitter.adopt(second.emitter);

      second.add(1);
      expect(seen, isEmpty);

      first.add(2);
      expect(seen, [2]);

      subscription
        ..cancel()
        ..cancel();
      first.add(3);
      expect(seen, [2]);
    });
  });
}
