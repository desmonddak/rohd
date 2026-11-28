// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// affected_tests_test.dart
// Tests of the key that says whether a test file could have been affected
// by a change, on a small package written for the purpose.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 5))
library;

import 'dart:convert';
import 'dart:io';

import 'package:rohd/src/utilities/result_store.dart';
import 'package:test/test.dart';

import '../tool/validation/affected_tests.dart';

void main() {
  late Directory package;
  late Directory records;

  void write(String path, String contents) => File('${package.path}/$path')
    ..createSync(recursive: true)
    ..writeAsStringSync(contents);

  /// The key of each test file as the package now is.
  Future<Map<String, String>> keys() async {
    final sources = TestSources(package.path);
    final files = testFiles(sources.root, const []);
    await sources.resolve(files);
    return {
      for (final file in files)
        file.substring(sources.root.length + 1): sources.key(file)
    };
  }

  /// The test files whose keys differ between [before] and now.
  Future<Set<String>> changed(Map<String, String> before) async {
    final now = await keys();
    return {
      for (final file in now.keys)
        if (now[file] != before[file]) file
    };
  }

  setUp(() {
    records = Directory.systemTemp.createTempSync('rohd_affected_records_');
    ResultStore.rootOverride = records;
    package = Directory.systemTemp.createTempSync('rohd_affected_');
    write('pubspec.yaml', 'name: sample\nenvironment:\n  sdk: ^3.6.0\n');
    // Resolved as it is, with no packages.
    write(
        '.dart_tool/package_config.json',
        jsonEncode({
          'configVersion': 2,
          'packages': [
            {
              'name': 'sample',
              'rootUri': '../',
              'packageUri': 'lib/',
              'languageVersion': '3.6'
            }
          ]
        }));
    // A library that offers everything, as the main library of a package
    // does.
    write('lib/sample.dart', '''
export 'src/adder.dart';
export 'src/shifter.dart';
export 'src/reader.dart';
''');
    write('lib/src/adder.dart', '''
import 'carry.dart';

/// Adds.
int add(int a, int b) => a + b + carry();
''');
    write('lib/src/carry.dart', 'int carry() => 0;\n');
    write('lib/src/shifter.dart', '''
int shift(int a) => a << 1;

extension Doubling on int {
  int get doubled => shift(this);
}
''');
    write('lib/src/reader.dart', '''
import 'dart:io';

String read(String path) => File(path).readAsStringSync();
''');
    write('test/adder_test.dart', '''
import 'package:sample/sample.dart';

void main() {
  add(1, 2);
}
''');
    write('test/shifter_test.dart', '''
import 'package:sample/sample.dart';

void main() {
  3.doubled;
}
''');
    write('test/reader_test.dart', '''
import 'package:sample/sample.dart';

void main() {
  read('data/vectors.txt');
}
''');
    write('data/vectors.txt', '1 2 3\n');
    write('data/other.txt', 'unused\n');
  });

  tearDown(() {
    ResultStore.rootOverride = null;
    package.deleteSync(recursive: true);
    records.deleteSync(recursive: true);
  });

  test('a key holds the code that can run, and not what is only offered',
      () async {
    final key = (await keys())['test/adder_test.dart']!;
    expect(key, contains('code test/adder_test.dart '));
    expect(key, contains('code package:sample/src/adder.dart '));
    // Named by what the test names.
    expect(key, contains('code package:sample/src/carry.dart '));
    // Imported with the rest, and never named: only what it offers.
    expect(key, contains('outline package:sample/src/shifter.dart '));
    expect(key, isNot(contains('code package:sample/src/shifter.dart ')));
    expect(key, contains('tool iverilog '));
    expect(key, contains('sdk '));
  });

  test('only the tests that a change could affect have a new key', () async {
    final before = await keys();
    expect(await changed(before), isEmpty);

    // The test that reads a file could read any, so it depends on every
    // file as it is written and is affected by every change.
    const reader = 'test/reader_test.dart';

    // The body of a function that one test reaches through another.
    write('lib/src/carry.dart', 'int carry() => 1;\n');
    expect(await changed(before), {'test/adder_test.dart', reader});
    write('lib/src/carry.dart', 'int carry() => 0;\n');

    // A comment and the layout are not code.
    write('lib/src/carry.dart', '// Nothing carried.\nint carry()  =>\n 0;\n');
    expect(await changed(before), {reader});

    // An extension is named by using it.
    write('lib/src/shifter.dart', '''
int shift(int a) => a << 2;

extension Doubling on int {
  int get doubled => shift(this);
}
''');
    expect(await changed(before), {'test/shifter_test.dart', reader});
  });

  test('a new name in a library that is only imported changes every key',
      () async {
    final before = await keys();
    // It could change what a name means, or the type of something declared
    // without one, in any library that imports it however indirectly.
    write('lib/src/carry.dart', 'int carry() => 0;\nint borrow() => 0;\n');
    expect(await changed(before), hasLength(3));
  });

  test('a test whose code can reach any file depends on every file', () async {
    final before = await keys();
    expect(before['test/reader_test.dart'], contains('every file '));
    expect(before['test/adder_test.dart'], isNot(contains('every file ')));
    write('data/other.txt', 'changed\n');
    expect(await changed(before), {'test/reader_test.dart'});
  });

  test('with code that is trusted, a test depends on the files it names',
      () async {
    Future<String> key() async {
      final sources = TestSources(package.path, trusted: {'rohd', 'sample'});
      final file = '${sources.root}/test/reader_test.dart';
      await sources.resolve([file]);
      return sources.key(file);
    }

    final before = await key();
    expect(before, isNot(contains('every file ')));
    expect(before, contains('read data/vectors.txt '));
    write('data/other.txt', 'changed\n');
    expect(await key(), before);
    write('data/vectors.txt', '4 5 6\n');
    expect(await key(), isNot(before));
  });

  test('what a library names is remembered until it or its imports change',
      () async {
    final sources = TestSources(package.path);
    final files = testFiles(sources.root, const []);
    expect(await sources.resolve(files), 8);
    expect(await TestSources(package.path).resolve(files), 0);

    // A body changed: that library alone.
    write('lib/src/carry.dart', 'int carry() => 2;\n');
    expect(await TestSources(package.path).resolve(files), 1);
    // What it offers changed: it, and all that import it however far.
    write('lib/src/carry.dart', 'int carry() => 2;\nint more() => 1;\n');
    expect(await TestSources(package.path).resolve(files), 6);
  });

  test('the files that passed are read from the report of a run', () {
    final report = File('${package.path}/report.json')
      ..writeAsStringSync([
        {
          'type': 'suite',
          'suite': {'id': 0, 'path': 'test/a_test.dart'}
        },
        {
          'type': 'suite',
          'suite': {'id': 1, 'path': 'test/b_test.dart'}
        },
        {
          'type': 'testStart',
          'test': {'id': 5, 'suiteID': 0}
        },
        {'type': 'testDone', 'testID': 5, 'result': 'success'},
        {
          'type': 'testStart',
          'test': {'id': 6, 'suiteID': 1}
        },
        {'type': 'testDone', 'testID': 6, 'result': 'failure'},
      ].map(jsonEncode).join('\n'));
    expect(passedFiles(report.path),
        {'test/a_test.dart': true, 'test/b_test.dart': false});
  });
}
