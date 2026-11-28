// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// module_signature_test.dart
// Tests of constructing modules from the signatures of their constructors.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
library;

import 'package:rohd/src/exploration/module_signature.dart';
import 'package:test/test.dart';

import 'exploration_test_modules.dart';

void main() {
  test('arguments are made up from the types of the parameters', () async {
    final signature = ModuleSignature.of(Chain);
    final made = signature.construct(const {}, number: 3, width: 5);
    final module = made.module as Chain;
    await module.build();
    expect(module.y.width, 5);
    expect(module.definitionName, 'Chain_W5_S3');
    expect(module.inputs.keys, ['a']);

    // A required parameter with no default has the size asked for, and one
    // that may be left out has its default or is left out.
    expect(made.point, {
      'a.width': 5,
      'stages': 3,
      'operation': ChainOperation.and,
      'invert': false,
      'enable?': false,
    });
    expect({
      for (final knob in signature.knobs.values) knob.path: knob.kind
    }, {
      'a.width': KnobKind.width,
      'stages': KnobKind.number,
      'operation': KnobKind.choice,
      'invert': KnobKind.toggle,
      'enable?': KnobKind.toggle,
    });
    expect(signature.knobs['operation']!.choices, ChainOperation.values);
    expect(signature.knobs['operation']!.base, ChainOperation.and);
    expect(signature.knobs['stages']!.base, isNull);
    // What a module is called is not a knob.
    expect(signature.knobs.keys, isNot(contains('name')));
  });

  test('a point says what each knob is', () async {
    final signature = ModuleSignature.of(Chain);
    final module = signature.construct(const {
      'a.width': 6,
      'stages': 2,
      'operation': ChainOperation.xor,
      'enable?': true,
    }).module;
    await module.build();
    expect(module.definitionName, 'Chain_W6_S2');
    // A signal named as an enable is one bit, whatever else is wide.
    expect(module.input('enable').width, 1);
    expect(module.dumpSystemVerilog(), contains('^'));
  });

  test('a constructor says what it does not accept by throwing', () {
    final signature = ModuleSignature.of(Chain);
    expect(() => signature.construct(const {'a.width': 2}),
        throwsA(isA<UnsupportedException>()));
    expect(() => signature.construct(const {'stages': 0}), throwsRangeError);
  });

  test('a clock and reset have no knobs, and a default is where one begins',
      () async {
    final signature = ModuleSignature.of(Tally);
    final made = signature.construct(const {});
    await made.module.build();
    expect(made.point, {'width': 4});
    expect(signature.knobs['width']!.base, 4);
    expect(made.module.input('clk').width, 1);
    expect(made.module.input('enable').width, 1);
  });

  test('lists and other classes are made up in the same way', () async {
    final signature = ModuleSignature.of(Selector);
    final made = signature.construct(const {}, width: 3, length: 4);
    await made.module.build();
    expect(made.point, {
      'choices.alternatives.length': 4,
      'choices.alternatives[].width': 3,
      'choices.select.width': 3,
    });
    expect(made.module.inputs.keys, hasLength(5));

    final wider = signature.construct(const {
      'choices.alternatives.length': 2,
      'choices.alternatives[].width': 9,
      'choices.select.width': 1,
    }).module;
    await wider.build();
    expect(wider.output('y').width, 9);
    expect(wider.inputs.keys, hasLength(3));
  });

  test('what cannot be made up is said, and where', () {
    expect(
        () => ModuleSignature.of(Applied).construct(const {}),
        throwsA(isA<NotSynthesizedException>()
            .having((e) => e.obstacle, 'obstacle', 'a function is needed')
            .having((e) => e.path, 'path', 'operation')));
    expect(() => ModuleSignature.of(String), throwsArgumentError);
  });

  test('the classes of a package are found', () {
    final names = ModuleSignature.inPackage('rohd')
        .map((signature) => signature.name)
        .toList();
    expect(names, containsAll(['And2Gate', 'Add', 'FlipFlop']));
    // Not one that cannot be instantiated, and none twice.
    expect(names, isNot(contains('Module')));
    expect(names.toSet(), hasLength(names.length));
    expect(
        ModuleSignature.inPackage('rohd',
            include: (library) => library.path.contains('/gates.dart')),
        isNotEmpty);
  });
}
