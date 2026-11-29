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

/// Whether there is a program called [name].
bool _has(String name) {
  try {
    return Process.runSync(name, ['--version']).exitCode == 0;
  } on ProcessException {
    return false;
  }
}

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

    // The body of a function that one test reaches through another.
    write('lib/src/carry.dart', 'int carry() => 1;\n');
    expect(await changed(before), {'test/adder_test.dart'});
    write('lib/src/carry.dart', 'int carry() => 0;\n');

    // A comment and the layout are not code.
    write('lib/src/carry.dart', '// Nothing carried.\nint carry()  =>\n 0;\n');
    expect(await changed(before), isEmpty);

    // An extension is named by using it.
    write('lib/src/shifter.dart', '''
int shift(int a) => a << 2;

extension Doubling on int {
  int get doubled => shift(this);
}
''');
    expect(await changed(before), {'test/shifter_test.dart'});
  });

  test('a package at an absolute path is read as source', () async {
    final other = Directory.systemTemp.createTempSync('rohd_affected_other_');
    addTearDown(() => other.deleteSync(recursive: true));
    final library = File('${other.path}/lib/other.dart')
      ..createSync(recursive: true)
      ..writeAsStringSync('int more() => 1;\n');
    write(
        '.dart_tool/package_config.json',
        jsonEncode({
          'configVersion': 2,
          'packages': [
            for (final (name, address) in [
              ('sample', '../'),
              ('other', other.uri.toString())
            ])
              {
                'name': name,
                'rootUri': address,
                'packageUri': 'lib/',
                'languageVersion': '3.6'
              }
          ]
        }));
    write('test/adder_test.dart', '''
import 'package:other/other.dart';

void main() {
  more();
}
''');

    // With nothing to say where it is from, it is what its address says.
    final fetched = await keys();
    library.writeAsStringSync('int more() => 2;\n');
    expect(await changed(fetched), isEmpty);

    // The lock file has it at a path, so it may be edited.
    write('pubspec.lock', '''
packages:
  other:
    dependency: "direct main"
    description:
      path: "${other.path}"
      relative: false
    source: path
    version: "0.0.0"
  test:
    dependency: "direct dev"
    description:
      name: test
      url: "https://pub.dev"
    source: hosted
    version: "1.25.0"
sdks:
  dart: ">=3.6.0 <4.0.0"
''');
    final before = await keys();
    expect(before['test/adder_test.dart'],
        contains('code package:other/other.dart '));
    library.writeAsStringSync('int more() => 3;\n');
    expect(await changed(before), {'test/adder_test.dart'});

    // What it names is not known while its own packages are not resolved.
    library.writeAsStringSync('''
import 'package:sample/src/carry.dart';

int more() => carry();
''');
    await expectLater(keys(), throwsStateError);
  });

  test('a new name in a library that is only imported changes every key',
      () async {
    final before = await keys();
    // It could change what a name means, or the type of something declared
    // without one, in any library that imports it however indirectly.
    write('lib/src/carry.dart', 'int carry() => 0;\nint borrow() => 0;\n');
    expect(await changed(before), hasLength(3));
  });

  test('a test depends on the files that its code names', () async {
    final before = await keys();
    const reader = 'test/reader_test.dart';
    expect(before[reader], contains('read data/vectors.txt '));
    expect(before[reader], isNot(contains('every file ')));
    write('data/other.txt', 'changed\n');
    expect(await changed(before), isEmpty);
    write('data/vectors.txt', '4 5 6\n');
    expect(await changed(before), {reader});
  });

  test('text that a value follows names all that begins with it', () async {
    write('test/reader_test.dart', r"""
import 'package:sample/sample.dart';

void main() {
  for (final name in ['vectors']) {
    read('data/$name.txt');
    read('data/more/expected_$name.txt');
  }
}
""");
    write('data/more/expected_vectors.txt', '1\n');
    write('data/more/notes.txt', 'unused\n');
    final before = await keys();
    write('data/more/expected_vectors.txt', '2\n');
    expect(await changed(before), {'test/reader_test.dart'});
    final after = await keys();
    write('data/other.txt', 'changed\n');
    expect(await changed(after), {'test/reader_test.dart'});
  });

  test('text that a value follows names only what begins with it', () async {
    write('test/reader_test.dart', r"""
import 'package:sample/sample.dart';

void main() {
  for (final name in ['vectors']) {
    read('data/more/expected_$name.txt');
  }
}
""");
    write('data/more/expected_vectors.txt', '1\n');
    write('data/more/notes.txt', 'unused\n');
    final before = await keys();
    write('data/more/notes.txt', 'changed\n');
    write('data/other.txt', 'changed\n');
    expect(await changed(before), isEmpty);
    write('data/more/expected_vectors.txt', '2\n');
    expect(await changed(before), {'test/reader_test.dart'});
  });

  test('a file that is named and is not there is in the key', () async {
    write('test/reader_test.dart', """
import 'package:sample/sample.dart';

void main() {
  read('data/later.txt');
}
""");
    final before = await keys();
    expect(before['test/reader_test.dart'], contains('data/later.txt absent'));
    write('data/later.txt', 'now\n');
    expect(await changed(before), {'test/reader_test.dart'});
  });

  test('what a run leaves is in no key', () async {
    write('test/reader_test.dart', r"""
import 'package:sample/sample.dart';

void main() {
  read('tmp_test/${1}.txt');
}
""");
    final before = await keys();
    write('tmp_test/1.txt', 'left by a run\n');
    expect(await changed(before), isEmpty);
  });

  test('what the version control ignores is in no key', () async {
    void git(List<String> arguments) =>
        Process.runSync('git', ['-C', package.path, ...arguments]);
    git(['init', '-q']);
    write('.gitignore', 'made/\n');
    write('test/reader_test.dart', r"""
import 'package:sample/sample.dart';

void main() {
  read('made/${1}.txt');
  read('data/${1}.txt');
}
""");
    final before = await keys();
    write('made/1.txt', 'left by a run\n');
    expect(await changed(before), isEmpty);
    write('data/1.txt', 'a source, though not yet kept\n');
    expect(await changed(before), {'test/reader_test.dart'});
  }, skip: _has('git') ? false : 'There is no git.');

  group('a test depends on every file if its code', () {
    // Each with whether the code can find a file that it does not name.
    const cases = {
      'asks where it runs': ('Directory.current.listSync();', true),
      'asks where the program is': ('Platform.script.toFilePath();', true),
      'goes above a directory': ("File('data/vectors.txt').parent;", true),
      'names the directory above': (r"File('data/../$main');", true),
      'names where it runs': ("Directory('.').listSync();", true),
      'runs a program that looks about': ("Process.runSync('bash', []);", true),
      'runs a program it is handed': ('Process.runSync(given, []);', true),
      'keeps how to run a program': ('final run = Process.runSync;', true),
      'runs a tool that reads what it is given': (
        "Process.runSync('iverilog', ['data/vectors.txt']);",
        false
      ),
      'runs a tool named once': ('Process.runSync(tool, []);', false),
      'runs each of some tools': (
        "for (final each in ['iverilog', tool]) { Process.runSync(each, []); }",
        false
      ),
      'runs each of some programs': (
        "for (final each in ['iverilog', 'sh']) { Process.runSync(each, []); }",
        true
      ),
      'runs what a getter works out': ('Process.runSync(worked, []);', true),
      'writes the ends of a range': (r"File('made_${1}..${2}');", false),
      'asks for the full path of what it names': (
        "File('data/vectors.txt').absolute.readAsStringSync();",
        false
      ),
      'runs a tool the environment may name': (
        "Process.runSync(Platform.environment['CXX'] ?? tool, []);",
        false
      ),
      'makes a place of its own': (
        r"File('${Directory.systemTemp.path}/made.txt');",
        false
      ),
      'splits text at a full stop': ("'a.b'.split('.');", false),
    };
    for (final MapEntry(key: what, value: (code, free)) in cases.entries) {
      test(what, () async {
        write('test/finder_test.dart', '''
import 'dart:io';

const tool = 'vvp';

String get worked => tool;

void main([String given = '']) {
  $code
}
''');
        final before = await keys();
        expect(before['test/finder_test.dart']!.contains('every file '), free,
            reason: before['test/finder_test.dart']);
        write('data/other.txt', 'changed\n');
        expect(
            await changed(before), free ? {'test/finder_test.dart'} : isEmpty);
      });
    }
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

  test('what a run opened is read from a trace of it', () {
    const trace = [
      '10 execve("/sdk/dartvm", ["dartvm", "test.snapshot"], 0x1) = 0',
      '10 openat(AT_FDCWD</p>, "data/a.txt", O_RDONLY) = 5</p/data/a.txt>',
      '10 openat(AT_FDCWD</p>, "gone.txt", O_RDONLY) = -1 ENOENT (No file)',
      '10 openat(AT_FDCWD</p>, "out.txt", O_WRONLY|O_CREAT) = 6</p/out.txt>',
      '10 openat(AT_FDCWD</p>, "data", O_RDONLY|O_DIRECTORY) = 7</p/data>',
      // A thread of the test, and programs that the thread starts.
      '10 clone3({flags=CLONE_VM|CLONE_THREAD}, 88) = 11',
      '11 clone(child_stack=NULL, flags=SIGCHLD) = 12',
      '12 execve("/usr/bin/iverilog", ["iverilog", "x.sv"], 0x1) = 0',
      '12 openat(AT_FDCWD</tmp/s>, "x.sv", O_RDONLY) = 3</tmp/s/x.sv>',
      '12 execve("tool/run.sh", ["tool/run.sh"], 0x1) = 0',
      // The compiler, and a thread of it.
      '10 vfork( <unfinished ...>',
      '20 execve("/sdk/aot", ["aot", "/sdk/frontend_server.snapshot"]) = 0',
      '10 <... vfork resumed>) = 20',
      '20 clone3({flags=CLONE_VM|CLONE_THREAD}, 88) = 21',
      '21 openat(AT_FDCWD</p>, "/p/t.dart", O_RDONLY) = 9</p/t.dart>',
    ];
    expect(openedIn(trace, '/p'), {
      '/sdk/dartvm',
      '/p/data/a.txt',
      '/p/data',
      '/usr/bin/iverilog',
      '/tmp/s/x.sv',
      '/p/tool/run.sh',
    });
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
