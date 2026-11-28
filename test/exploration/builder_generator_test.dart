// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// builder_generator_test.dart
// Tests that the signatures used by the tests of exploration are what
// generate_builders.dart writes for the modules of those tests.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 5))
library;

import 'dart:io';

import 'package:test/test.dart';

import '../../tool/exploration/generate_builders.dart';

void main() {
  test('the signatures of the test modules are as the generator writes them',
      () async {
    const written = 'test/exploration/exploration_test_builders.g.dart';
    final generator =
        BuilderGenerator(output: written, variable: 'testSignatures');
    await generator.read(BuilderGenerator.sources(
        const ['test/exploration/exploration_test_modules.dart']));

    // Within the package, so that it is formatted as the package's files
    // are.
    final scratch = Directory('.dart_tool/rohd_builder_test')
      ..createSync(recursive: true);
    addTearDown(() => scratch.deleteSync(recursive: true));
    final file = File('${scratch.path}/exploration_test_builders.g.dart')
      ..writeAsStringSync(generator.write(what: 'the tests of exploration'));
    final formatted =
        Process.runSync(Platform.resolvedExecutable, ['format', file.path]);
    expect(formatted.exitCode, 0, reason: '${formatted.stderr}');

    // All but the year, which is the year it was written.
    List<String> lines(File file) => file
        .readAsLinesSync()
        .where((line) => !line.startsWith('// Copyright'))
        .toList();
    expect(lines(file), lines(File(written)),
        reason: 'Write it again with:\n'
            'dart run tool/exploration/generate_builders.dart --out $written '
            '--name testSignatures --what "the tests of exploration" '
            'test/exploration/exploration_test_modules.dart');
  });
}
