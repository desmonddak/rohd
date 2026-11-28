// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// module_fingerprints_test.dart
// Tests of the fingerprints that identify generated hardware.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

/// One bit operation on two inputs, as a submodule with a definition.
class _Combine extends Module {
  Logic get y => output('y');

  _Combine(Logic a, Logic b,
      {bool or = false, String definitionName = 'Combine', super.name = 'c'})
      : super(definitionName: definitionName) {
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    addOutput('y', width: a.width) <= (or ? a | b : a & b);
  }
}

/// Two submodules built by `combine`, one fed by the other.
class _Pair extends Module {
  late final Module first;

  _Pair(Logic a, Logic b,
      {_Combine Function(Logic a, Logic b) combine = _Combine.new,
      String definitionName = 'Pair'})
      : super(definitionName: definitionName, name: 'pair') {
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    final inner = combine(a, b);
    first = inner;
    addOutput('y', width: a.width) <= combine(inner.y, b).y;
  }
}

/// A [_Pair] beside another whose submodules, also called `Combine`, are
/// not the same hardware, so that the two definitions are given different
/// names.
class _Crowded extends Module {
  late final _Pair pair;

  _Crowded(Logic a, Logic b) : super(name: 'crowded') {
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    final other = _Pair(a, b,
        combine: (a, b) => _Combine(a, b, or: true), definitionName: 'OrPair');
    pair = _Pair(other.output('y'), b);
    addOutput('y', width: a.width) <= pair.output('y');
  }
}

Future<ModuleFingerprints> _fingerprints(Module module) async {
  await module.build();
  return ModuleFingerprints(module);
}

void main() {
  test('the same hardware has the same fingerprints, whatever it is called',
      () async {
    final one = _Pair(Logic(width: 4), Logic(width: 4));
    final two =
        _Pair(Logic(width: 4), Logic(width: 4), definitionName: 'Another');
    final first = await _fingerprints(one);
    final second = await _fingerprints(two);
    expect(first.closed(one), second.closed(two));
    expect(first.open(one), second.open(two));
    expect(first.ports(one), second.ports(two));
    expect(first.closed(one), hasLength(64));
    expect(
        {first.closed(one), first.open(one), first.ports(one)}, hasLength(3));
  });

  test('a different width is different hardware', () async {
    final narrow = _Pair(Logic(width: 4), Logic(width: 4));
    final wide = _Pair(Logic(width: 5), Logic(width: 5));
    final first = await _fingerprints(narrow);
    final second = await _fingerprints(wide);
    expect(first.closed(narrow), isNot(second.closed(wide)));
    expect(first.open(narrow), isNot(second.open(wide)));
    expect(first.ports(narrow), isNot(second.ports(wide)));
  });

  test(
      'a submodule replaced by one with the same ports changes only the '
      'closed fingerprint', () async {
    final and = _Pair(Logic(width: 4), Logic(width: 4));
    final or = _Pair(Logic(width: 4), Logic(width: 4),
        combine: (a, b) => _Combine(a, b, or: true));
    final first = await _fingerprints(and);
    final second = await _fingerprints(or);
    expect(first.open(and), second.open(or));
    expect(first.ports(and), second.ports(or));
    expect(first.closed(and), isNot(second.closed(or)));
    expect(first.closed(and.first), isNot(second.closed(or.first)));
    expect(first.ports(and.first), second.ports(or.first));
  });

  test('a module has the same fingerprints under any parent', () async {
    final alone = _Pair(Logic(width: 4), Logic(width: 4));
    final crowded = _Crowded(Logic(width: 4), Logic(width: 4));
    final first = await _fingerprints(alone);
    final second = await _fingerprints(crowded);

    // The definition of the submodule is named differently in the two.
    final names = SynthBuilder(crowded, SystemVerilogSynthesizer());
    expect(names.instanceTypeOf(crowded.pair.first), isNot('Combine'));

    expect(second.closed(crowded.pair), first.closed(alone));
    expect(second.closed(crowded.pair.first), first.closed(alone.first));
    expect(second.definitions, hasLength(5));
  });

  test('a gate written inline in its parent has no fingerprint', () async {
    final module = _Combine(Logic(width: 4), Logic(width: 4));
    final fingerprints = await _fingerprints(module);
    final gate = module.subModules.single;
    expect(gate, isA<And2Gate>());
    expect(fingerprints.closed(gate), isNull);
    expect(fingerprints.open(gate), isNull);
    expect(fingerprints.ports(gate), isNull);
  });
}
