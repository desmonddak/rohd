// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_wiring_bindings_test.dart
// Search-free bindings of dependent-width wiring to general specifications.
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

typedef _Configuration = ({
  int width,
  int otherWidth,
  int start,
  int length,
  int copies,
});

Future<({LeanModel model, LeanChecks checks})> _binding(
    _Configuration c) async {
  final (:width, :otherWidth, :start, :length, :copies) = c;
  final model = await leanDutModel(
      'Wiring_W${width}_M${otherWidth}_S${start}_L${length}_N$copies',
      {'a': width, 'b': otherWidth},
      (i) => {
            'sliced': i['a']!.getRange(start, start + length),
            'concatenated': [i['a']!, i['b']!].concat(),
            'replicated': i['a']!.replicate(copies),
          });
  final t = model.topName;
  final checks = LeanChecks()..add(model, '''
theorem ${t}_slice (a : BitVec $width) (b : BitVec $otherWidth) (i : Nat) :
    ($t a b).sliced.getLsbD i =
      (decide (i < $length) && a.getLsbD ($start + i)) := by
  simpa [$t] using (Spec.slice_bit a $start $length i)

theorem ${t}_concat (a : BitVec $width) (b : BitVec $otherWidth) :
    ($t a b).concatenated.toNat = a.toNat * 2 ^ $otherWidth + b.toNat := by
  exact Spec.concat_toNat a b

theorem ${t}_replicate (a : BitVec $width) (b : BitVec $otherWidth) (i : Nat) :
    ($t a b).replicated.getLsbD i =
      (decide (i < $width * $copies) && a.getLsbD (i % $width)) := by
  simpa [$t] using (Spec.replicate_bit a $copies i)
#kernel_checked ${t}_slice
#kernel_checked ${t}_concat
#kernel_checked ${t}_replicate
''', imports: const ['Rohd.Spec.Gates']);
  return (model: model, checks: checks);
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // General lemmas discharge each new layout without SAT search or a sweep
  // over data values. A different layout still requires its own binding.
  test('dependent-width wiring is bound to generic bit and value laws',
      () async {
    final checks = LeanChecks();
    for (final width in [1, 2, 63, 64, 65, 128, 200]) {
      for (final copies in [1, 2, 3]) {
        final c = (
          width: width,
          otherWidth: width == 1 ? 3 : 1,
          start: width == 1 ? 0 : width ~/ 2,
          length: width == 1 ? 1 : width - width ~/ 2,
          copies: copies
        );
        final binding = await _binding(c);
        checks.addAll(binding.checks);
        if (copies == 2) {
          checks.add(binding.model, binding.model.sampledGuards(random: 16),
              suffix: 'Cosim');
          expectSystemVerilogAgrees(binding.model);
        }
        await Simulator.reset();
      }
    }
    await checks.run();
  });
}
