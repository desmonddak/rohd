// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// module_signature_test.dart
// Tests of constructing modules from the signatures of their constructors,
// as generate_builders.dart wrote them for the modules of these tests.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
library;

import 'package:rohd/rohd.dart';
import 'package:rohd/src/exploration/module_signature.dart';
import 'package:test/test.dart';

import 'exploration_test_builders.g.dart';
import 'exploration_test_modules.dart';

/// The signature of the class called [name], as new as if nothing had been
/// built from it.
ModuleSignature _signature(String name) =>
    testSignatures.firstWhere((signature) => signature.name == name);

void main() {
  test('arguments are made up from the types of the parameters', () async {
    final signature = _signature('Chain');
    expect(signature.library, 'exploration_test_modules.dart');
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
    final signature = _signature('Chain');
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

  test('packed codec is available for both explicit and nested typed values',
      () async {
    final probe = _signature('CodecProbe').construct(const {}).module
        as CodecProbe<dynamic>;
    await probe.build();
    expect(probe.payload.valueCodec, same(LogicValueCodec.logicValue));
    final bits = LogicValue.ofString('10xz');
    expect(probe.codec.encode(probe.codec.decode(bits)), bits);
  });

  test('a constructor says what it does not accept by throwing', () {
    final signature = _signature('Chain');
    expect(() => signature.construct(const {'a.width': 2}),
        throwsA(isA<UnsupportedException>()));
    expect(() => signature.construct(const {'stages': 0}), throwsRangeError);
  });

  test('a clock and reset have no knobs, and a default is where one begins',
      () async {
    final signature = _signature('Tally');
    final made = signature.construct(const {});
    await made.module.build();
    expect(made.point, {'width': 4});
    expect(signature.knobs['width']!.base, 4);
    expect(made.module.input('clk').width, 1);
    expect(made.module.input('enable').width, 1);
  });

  test('lists and other classes are made up in the same way', () async {
    final signature = _signature('Selector');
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

  test('a function is one of those that would do', () async {
    // An operator, for a function from signals to a signal.
    final applied = _signature('Applied');
    final and = applied.construct(const {}, width: 3).module;
    await and.build();
    expect(and.dumpSystemVerilog(), contains('&'));
    expect(applied.knobs['operation']!.kind, KnobKind.choice);
    expect(applied.knobs['operation']!.choices, ['and', 'or', 'xor']);
    final xor = applied.construct(const {'operation': 'xor'}).module;
    await xor.build();
    expect(xor.dumpSystemVerilog(), contains('^'));

    // A constructor, for a function that makes a module.
    final delegating = _signature('Delegating');
    final made = delegating.construct(const {'make': 'OrCombiner'});
    await made.module.build();
    expect(made.module.subModules.single, isA<OrCombiner>());
    expect(delegating.knobs['make']!.choices, ['AndCombiner', 'OrCombiner']);
    // A number that may be left out is left out unless it is asked for.
    expect(made.point, containsPair('times?', false));
    final twice =
        delegating.construct(const {'times?': true, 'times': 2}).module;
    await twice.build();
    expect(twice.subModules, hasLength(2));
    expect(twice.subModules.first, isA<AndCombiner>());
  });

  test('what cannot be made up is said, and where', () {
    expect(
        () => _signature('Shaped').construct(const {}),
        throwsA(isA<NotSynthesizedException>()
            .having((e) => e.obstacle, 'obstacle', 'a function is needed')
            .having((e) => e.path, 'path', 'widthOf')));
  });

  test('every class that can be instantiated has a signature, once', () {
    expect(testSignatures.map((signature) => signature.name), [
      'AndCombiner',
      'Applied',
      'Chain',
      'CodecProbe',
      'Delegating',
      'OrCombiner',
      'Selector',
      'Shaped',
      'Tally'
    ]);
  });
}
