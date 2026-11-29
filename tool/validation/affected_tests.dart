// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// affected_tests.dart
// Runs the test files that a change could have affected, and no others.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:convert';
import 'dart:io';

import 'package:analyzer/dart/analysis/analysis_context_collection.dart';
import 'package:analyzer/dart/analysis/results.dart';
import 'package:analyzer/dart/analysis/utilities.dart';
import 'package:analyzer/dart/ast/ast.dart';
import 'package:analyzer/dart/ast/token.dart';
import 'package:analyzer/dart/ast/visitor.dart';
import 'package:analyzer/dart/element/element.dart';
import 'package:crypto/crypto.dart';
import 'package:rohd/src/utilities/result_store.dart';

String _hash(String text) => sha256.convert(utf8.encode(text)).toString();

/// One Dart library among those whose source decides what a test does: a
/// file of the package under test or of a package it depends on by path.
class SourceLibrary {
  /// Where the file is.
  final String path;

  /// What it is called wherever the package is checked out: its `package:`
  /// address, or its path within the package.
  final String id;

  /// Identifies its code: every token of it and of its parts, without
  /// comments or layout.
  late final String code;

  /// Identifies what it offers to a library that imports it: its code
  /// without the bodies of its functions.
  late final String outline;

  /// The libraries it imports or exports that are also sources, by path.
  final Set<String> imports = {};

  /// The files that are parts of it, by id. Their code is in [code].
  final Set<String> parts = {};

  /// The files that are parts of it, by path.
  final Set<String> partFiles = {};

  /// The libraries one of which it imports or exports, depending on where
  /// the program runs, by path. The names in its code are resolved to one
  /// of them and the program may run another, so it counts as naming all.
  final Set<String> alternatives = {};

  /// The libraries with a declaration that its code names, by id. This is
  /// known only once it has been resolved.
  Set<String>? uses;

  /// The ways its code has of making a path that is not written out: see
  /// [TestSources].
  Set<String> touches = {};

  /// The text written out in its code that a path could be or begin with.
  /// What only begins one, because a value follows it, ends in `*`.
  Set<String> paths = {};

  /// The programs its code runs, by what they are called.
  Set<String> programs = {};

  /// The text written out in its code that could be the name of a setting
  /// in the environment.
  Set<String> settings = {};

  SourceLibrary._(this.path, this.id);
}

/// The packages that [lock], the text of a `pubspec.lock`, has at a path
/// and not fetched: they are source that may be edited, wherever they are.
Set<String> pathPackages(String lock) {
  final entry = RegExp(r'^  (\S+):\s*$');
  final found = <String>{};
  String? name;
  for (final line in const LineSplitter().convert(lock)) {
    final named = entry.firstMatch(line);
    if (named != null) {
      name = named.group(1);
    } else if (name != null && line.trim() == 'source: path') {
      found.add(name);
    }
  }
  return found;
}

/// The source that the tests of a package depend on, and from it a key for
/// each test file that changes whenever what the test does could.
///
/// A test file can be left out of a run when it passed before and its key
/// is the same. The key is made of:
///
/// - the code of every library that could run when the test runs. Code in
///   a library runs only if something names a declaration of it, so these
///   are the libraries reached from the test file by naming, however they
///   are imported: a library that exports a hundred others brings in only
///   those whose declarations are used;
/// - the outline of every other library the test imports, directly or
///   through another, because a name added there can change what a name in
///   the test means or make it ambiguous;
/// - the versions of the Dart SDK and of every package not read here;
/// - the tools that tests run, by the version each reports, and the
///   SystemC headers found;
/// - the settings in the environment whose names are written out in code
///   that can run, and all that begin with `ROHD_`;
/// - the files that a test can read. Tests run in the directory of the
///   package, so a file of the package is read through a path that begins
///   with the name of something at the top of the package, and that name
///   comes from somewhere:
///   - written out in code that can run, in which case what the text
///     names is in the key: the file, or all that the directory holds, or
///     that nothing is there. Text that a value follows names the
///     directory it is in;
///   - made by a trusted library ([trusted], [contained]) by a convention
///     of its own, in which case the directories it reads by convention
///     are in the key;
///   - found, by code that is not trusted, from where the program is: the
///     current directory, the place of the script or of the packages, the
///     directory above another, what a link leads to, or a program that
///     is not known to read only what it is given
///     ([programs]). Then every file of the package is in the key and the
///     test is run again after any change at all. `--free` lists these.
///
/// Only sources count as files: what the version control ignores was made
/// by a run and is in no key.
///
/// Comments and layout are in none of it.
///
/// Four things are taken on trust: that a library of ROHD opens a file of
/// the package only if a caller names it or its own convention does; that
/// the name of something at the top of the package is written whole, not
/// put together; that a path is added to and not taken apart, other than
/// by asking for the directory above; and that a test does not read what
/// another test made.
/// What can be checked is, by [checkCoverage].
class TestSources {
  /// The directory of the package under test.
  final String root;

  /// Every library read, by path.
  final Map<String, SourceLibrary> libraries = {};

  /// Where the packages that are read as source are, by name. The rest are
  /// known by version alone.
  final Map<String, String> _packages = {};

  /// What identifies everything that is not read as source.
  late final String _surroundings;

  /// The packages whose libraries are trusted to reach a file only as
  /// their callers direct or as [contained] says.
  final Set<String> trusted;

  /// Libraries that reach files or processes only as their callers direct,
  /// by id, each with the directories it reads by a convention of its own,
  /// relative to its package and to the package under test.
  final Map<String, List<String>> contained;

  /// The programs that read only the files they are given, by what they
  /// are called.
  final Set<String> programs;

  /// The programs that tests of hardware run and that read only the files
  /// they are given.
  static const containedPrograms = {
    'iverilog', 'vvp', 'verilator', 'g++', 'c++', 'gcc', 'cc', 'clang++', //
    'ccache', 'yosys', 'fst2vcd', 'vcd2fst', 'which', 'where', 'chmod',
  };

  /// What ROHD's libraries read by convention: the Lean libraries read the
  /// hand-written Lean sources and the package's record of the checks that
  /// have passed. The rest run the tools that every key
  /// names, keep records that change no result, and read and write what
  /// their callers name.
  static const rohdContained = <String, List<String>>{
    'package:rohd/src/formal/lean_engine.dart': [
      'lean',
      'test/formal/lean_proved.txt'
    ],
    'package:rohd/src/formal/lean_checks.dart': ['lean'],
    'package:rohd/src/formal/lean_project.dart': ['lean'],
  };

  /// The tools whose versions are in every key, each as a command that
  /// prints its version.
  static const tools = [
    ['iverilog', '-V'],
    ['verilator', '--version'],
    ['g++', '--version'],
    ['c++', '--version'],
    ['elan', '--version'],
    ['yosys', '-V'],
  ];

  /// Settings in the environment whose values are in no key: where records
  /// are kept and how much is done at once, where programs are looked for,
  /// which matters only through the tools found, and where the program
  /// runs, which code that reads it can find any file from.
  static const _indifferent = {
    'ROHD_CACHE', 'ROHD_IGNORE_CACHE', 'ROHD_LEAN_WORKERS', 'PATH', 'HOME', //
    'ROHD_RECORD_PROOFS',
    'USERPROFILE', 'XDG_CACHE_HOME', 'PWD', 'OLDPWD', 'INIT_CWD',
  };

  /// The sources of the package at [root], whose packages have been
  /// resolved (`dart pub get`). [contained] adds to [rohdContained].
  TestSources(String root,
      {this.trusted = const {'rohd'},
      Map<String, List<String>> contained = const {},
      Set<String> programs = const {}})
      : root = Directory(root).absolute.path,
        contained = {...rohdContained, ...contained},
        programs = {...containedPrograms, ...programs} {
    final file = File('${this.root}/.dart_tool/package_config.json');
    final configuration =
        jsonDecode(file.readAsStringSync()) as Map<String, dynamic>;
    final others = <String>[];
    final lock = File('${this.root}/pubspec.lock');
    final atPath = lock.existsSync()
        ? pathPackages(lock.readAsStringSync())
        : const <String>{};
    for (final package
        in (configuration['packages'] as List).cast<Map<String, dynamic>>()) {
      final address = package['rootUri'] as String;
      others.add('${package['name']} $address');
      // A package named by a relative address is beside this one, and one
      // that the lock file has at a path is wherever that is. Either may
      // be edited. Any other is fetched, and is what its version says.
      if (!address.contains(':') || atPath.contains(package['name'])) {
        _packages[package['name'] as String] = File.fromUri(file.parent.uri
                .resolve(address.endsWith('/') ? address : '$address/')
                .resolve(package['packageUri'] as String? ?? ''))
            .path;
      }
    }
    final settings = File('${this.root}/dart_test.yaml');
    final environment = Platform.environment.entries
        .where((entry) =>
            entry.key.startsWith('ROHD_') && !_indifferent.contains(entry.key))
        .map((entry) => '${entry.key}=${entry.value}')
        .toList()
      ..sort();
    // The places where ROHD looks for SystemC.
    final systemC = [
      for (final home in ['/opt/systemc', '/usr'])
        File('$home/include/sysc/kernel/sc_ver.h')
    ].where((file) => file.existsSync());
    final sdk = Platform.version.split(' ').first;
    _surroundings = [
      'sdk $sdk on ${Platform.operatingSystem}',
      for (final header in systemC)
        'tool systemc ${header.path} ${_hash(header.readAsStringSync())}',
      'packages ${_hash((others..sort()).join('\n'))}',
      if (settings.existsSync())
        'settings ${_hash(settings.readAsStringSync())}',
      for (final setting in environment) 'environment $setting',
      for (final tool in tools) 'tool ${tool.first} ${_version(tool)}',
    ].join('\n');
  }

  static String _version(List<String> command) {
    for (final executable in [
      command.first,
      '${Platform.environment['HOME']}/.elan/bin/${command.first}'
    ]) {
      try {
        final result = Process.runSync(executable, command.sublist(1));
        return '${result.stdout}${result.stderr}'.trim().split('\n').first;
      } on ProcessException {
        continue;
      }
    }
    return 'absent';
  }

  /// What the file at [path] is called wherever the package is.
  String _id(String path) {
    for (final package in _packages.entries) {
      if (package.value.endsWith('/lib/') && path.startsWith(package.value)) {
        return 'package:${package.key}/'
            '${path.substring(package.value.length)}';
      }
    }
    return path.startsWith('$root/') ? path.substring(root.length + 1) : path;
  }

  /// The path of the source that [uri] names in the file at [from], or
  /// null if it is not one that is read here.
  String? _resolve(String uri, String from) {
    final address = Uri.parse(uri);
    if (address.isScheme('dart')) {
      return null;
    }
    if (address.isScheme('package')) {
      final lib = _packages[address.pathSegments.first];
      return lib == null || !lib.endsWith('/lib/')
          ? null
          : '$lib${address.pathSegments.skip(1).join('/')}';
    }
    final path = File.fromUri(File(from).absolute.uri.resolveUri(address)).path;
    return _packages.values.any((package) => path.startsWith(
            package.endsWith('/lib/')
                ? package.substring(0, package.length - 4)
                : package))
        ? path
        : null;
  }

  /// Reads the library at [path] and every library it imports, directly
  /// or through another.
  SourceLibrary read(String path) {
    final absolute = File(path).absolute.path;
    final known = libraries[absolute];
    if (known != null) {
      return known;
    }
    final library =
        libraries[absolute] = SourceLibrary._(absolute, _id(absolute));
    final code = StringBuffer();
    final outline = StringBuffer();
    final imported = <String>[];
    void take(String file) {
      final unit = parseString(
              content: File(file).readAsStringSync(),
              path: file,
              throwIfDiagnostics: false)
          .unit;
      final bodies = _Bodies();
      unit.accept(bodies);
      var body = 0;
      for (Token? token = unit.beginToken;
          token != null && !token.isEof;
          token = token.next) {
        code
          ..write(token.lexeme)
          ..write(' ');
        while (body < bodies.ranges.length &&
            bodies.ranges[body].$2 <= token.offset) {
          body++;
        }
        if (body == bodies.ranges.length ||
            token.offset < bodies.ranges[body].$1) {
          outline
            ..write(token.lexeme)
            ..write(' ');
        }
      }
      for (final directive in unit.directives) {
        if (directive is NamespaceDirective) {
          // Whichever of the alternatives is taken, all may be.
          for (final uri in [
            directive.uri.stringValue,
            for (final alternative in directive.configurations)
              alternative.uri.stringValue
          ]) {
            final source = uri == null ? null : _resolve(uri, file);
            if (source != null && File(source).existsSync()) {
              imported.add(source);
              if (directive.configurations.isNotEmpty) {
                library.alternatives.add(source);
              }
            }
          }
        } else if (directive is PartDirective) {
          final part = _resolve(directive.uri.stringValue ?? '', file);
          if (part != null && File(part).existsSync()) {
            library.parts.add(_id(part));
            library.partFiles.add(part);
            take(part);
          }
        }
      }
    }

    take(absolute);
    library
      ..code = _hash(code.toString())
      ..outline = _hash(outline.toString());
    for (final source in imported) {
      library.imports.add(read(source).path);
    }
    return library;
  }

  /// Everything reached from [start] by following [next], with [start].
  Set<SourceLibrary> _closure(SourceLibrary start,
      Iterable<SourceLibrary> Function(SourceLibrary library) next) {
    final reached = <SourceLibrary>{};
    final pending = [start];
    while (pending.isNotEmpty) {
      final library = pending.removeLast();
      if (reached.add(library)) {
        pending.addAll(next(library));
      }
    }
    return reached;
  }

  /// The library read from [path], and those it imports however indirectly.
  Set<SourceLibrary> imported(String path) => _closure(
      read(path), (library) => library.imports.map((path) => libraries[path]!));

  final Map<String, SourceLibrary> _byId = {};

  /// The library read from [path], and those whose code could run when its
  /// code does. [resolve] must have been given it first.
  Set<SourceLibrary> used(String path) {
    if (_byId.length != libraries.length) {
      _byId
        ..clear()
        ..addAll({for (final library in libraries.values) library.id: library});
    }
    return _closure(
        read(path),
        (library) => [
              for (final id in library.uses!)
                if (_byId[id] != null) _byId[id]!,
              for (final path in library.alternatives) libraries[path]!,
              // One reached by a name through an export may stand for
              // another.
              for (final other in libraries.values)
                if (other.alternatives.contains(library.path))
                  for (final path in other.alternatives) libraries[path]!
            ]);
  }

  /// Finds what each of the libraries read from [paths], and each they
  /// import, names. What a library names depends on its own code and on
  /// the outlines of what it imports, and is remembered against those, so
  /// only libraries for which either has changed are resolved again.
  ///
  /// Returns how many were resolved.
  Future<int> resolve(Iterable<String> paths) async {
    final store = ResultStore('uses');
    final wanted = <SourceLibrary>{for (final path in paths) ...imported(path)};
    final unknown = <SourceLibrary, String>{};
    for (final library in wanted) {
      if (library.uses != null) {
        continue;
      }
      final outlines = [
        for (final other in imported(library.path))
          '${other.id} ${other.outline}'
      ]..sort();
      final text = 'What a library names, as of 6.\n'
          '${library.id} ${library.code}\n${_hash(outlines.join('\n'))}';
      final known = store.lookup(text);
      if (known == null) {
        unknown[library] = text;
      } else {
        final found = jsonDecode(known.output) as Map<String, dynamic>;
        library
          ..uses = (found['uses'] as List).cast<String>().toSet()
          ..touches = (found['touches'] as List).cast<String>().toSet()
          ..paths = (found['paths'] as List).cast<String>().toSet()
          ..programs = (found['programs'] as List).cast<String>().toSet()
          ..settings = (found['settings'] as List).cast<String>().toSet();
      }
    }
    if (unknown.isEmpty) {
      return 0;
    }

    final roots = {
      for (final library in unknown.keys)
        _packages.values
            .map((package) => package.endsWith('/lib/')
                ? package.substring(0, package.length - 5)
                : package.substring(0, package.length - 1))
            .where((package) => library.path.startsWith('$package/'))
            .reduce((a, b) => a.length > b.length ? a : b)
    };
    final collection = AnalysisContextCollection(includedPaths: roots.toList());
    for (final entry in unknown.entries) {
      final library = entry.key;
      final session = collection.contextFor(library.path).currentSession;
      final result = await session.getResolvedLibrary(library.path);
      if (result is! ResolvedLibraryResult) {
        throw StateError('${library.path} could not be resolved.');
      }
      // A name from a package that is not found where the library is has
      // no declaration, and would be left out of what the library names.
      for (final unit in result.units) {
        for (final directive
            in unit.unit.directives.whereType<UriBasedDirective>()) {
          final uri = Uri.tryParse(directive.uri.stringValue ?? '');
          if (uri != null &&
              uri.isScheme('package') &&
              session.uriConverter.uriToPath(uri) == null) {
            throw StateError('${library.path} names $uri, which is not '
                'found from there. Run `dart pub get` in the package that '
                'holds it.');
          }
        }
      }
      final settled = _Settled();
      for (final unit in result.units) {
        unit.unit.accept(settled);
      }
      final names = _Names(result.element.uri, settled.values);
      for (final unit in result.units) {
        unit.unit.accept(names);
      }
      library
        ..uses = {
          for (final uri in names.libraries)
            if (session.uriConverter.uriToPath(uri) case final path?) _id(path)
        }
        ..touches = names.finds
        ..paths = names.written
        ..programs = names.programs
        ..settings = names.settings;
      store.record(entry.value,
          output: jsonEncode({
            'uses': library.uses!.toList()..sort(),
            'touches': library.touches.toList()..sort(),
            'paths': library.paths.toList()..sort(),
            'programs': library.programs.toList()..sort(),
            'settings': library.settings.toList()..sort()
          }));
    }
    return unknown.length;
  }

  static final _extension = RegExp(r'^[\w-]+\.\w{1,8}$');

  final Map<String, List<String>> _listed = {};

  /// The sources under [directory], each as a path within it: the files
  /// that the version control keeps or would keep. Where there is no
  /// version control, every file but those in the directories that tools
  /// are known to leave.
  List<String> _sources(String directory) => _listed[directory] ??= () {
        try {
          final listed = Process.runSync('git',
              ['-C', directory, 'ls-files', '-z', '-co', '--exclude-standard'],
              stdoutEncoding: utf8);
          if (listed.exitCode == 0) {
            return (listed.stdout as String)
                .split('\x00')
                .where((file) =>
                    file.isNotEmpty && File('$directory/$file').existsSync())
                .toList()
              ..sort();
          }
        } on ProcessException {
          // As where there is no version control.
        }
        final left = RegExp(r'(^|/)(\.[^/]+|build|tmp_test|coverage|'
            'node_modules)/');
        return Directory(directory)
            .listSync(recursive: true, followLinks: false)
            .whereType<File>()
            .map((file) => file.path.substring(directory.length + 1))
            .where((file) => !left.hasMatch(file))
            .toList()
          ..sort();
      }();

  final Map<String, String> _directories = {};

  /// Identifies the sources at [path], a file or a directory, and of those
  /// directly in a directory only the ones whose names begin with
  /// [begins].
  String _contents(String path, {String begins = ''}) =>
      _directories['$path\n$begins'] ??= () {
        // The directory whose sources are listed, and where in it.
        final String home;
        final String within;
        if (path == root || path.startsWith('$root/')) {
          // One listing serves every place in the package.
          home = root;
          within = path == root ? '' : path.substring(root.length + 1);
        } else if (FileSystemEntity.isDirectorySync(path)) {
          home = path;
          within = '';
        } else {
          home = File(path).parent.path;
          within = path.substring(home.length + 1);
        }
        if (!Directory(home).existsSync()) {
          return 'absent';
        }
        final files = [
          for (final file in _sources(home))
            if (within.isEmpty
                ? file.startsWith(begins)
                : file == within || file.startsWith('$within/$begins'))
              file
        ];
        if (files.isEmpty) {
          return 'absent';
        }
        return sha256.convert([
          for (final file in files) ...[
            ...utf8.encode(file),
            ...File('$home/$file').readAsBytesSync()
          ]
        ]).toString();
      }();

  /// What is at the top of the package and is or holds a source, by name.
  late final Set<String> _top = {
    for (final file in _sources(root)) file.split('/').first
  };

  /// What the test file at [path] can read: the reasons its code can find
  /// a file that is not named, if it has any, and the places that are
  /// named, each by what to call it with where it is and how the names in
  /// it begin.
  (List<String>, Map<String, (String, String)>) _reads(String path) {
    final runs = used(path);
    // The places that a trusted library reads by its own convention and
    // the places written out in the rest.
    final read = <String, (String, String)>{};
    final reasons = <String>[];
    for (final library in runs) {
      final package =
          library.id.startsWith('package:') ? library.id.split('/').first : '';
      final directories = contained[library.id];
      if (directories != null) {
        final home = package.isEmpty
            ? '$root/'
            : library.path.substring(
                0,
                library.path.length -
                    library.id.length +
                    library.id.indexOf('/') -
                    'lib'.length);
        for (final directory in directories) {
          read['$package $directory'.trim()] = ('$home$directory', '');
          read[directory] = ('$root/$directory', '');
        }
      } else if (!trusted.contains(package.replaceFirst('package:', ''))) {
        if (library.touches.isNotEmpty) {
          reasons.add('reaches ${library.id} '
              '${(library.touches.toList()..sort()).join(' ')}');
        }
        for (final program in library.programs) {
          if (!programs.contains(program)) {
            reasons.add('reaches ${library.id} runs $program');
          }
        }
        for (final written in library.paths) {
          final begins = written.endsWith('*');
          final parts = written
              .substring(0, written.length - (begins ? 1 : 0))
              .split('/')
              .where((part) => part != '.')
              .toList();
          if (parts.every((part) => part.isEmpty)) {
            // The directory of the package itself.
            reasons.add('reaches ${library.id} names .');
            continue;
          }
          if (parts.first.isEmpty) {
            // A full path, which is of no package.
            continue;
          }
          // What a value follows may be the start of a name.
          final start = begins ? parts.removeLast() : '';
          parts.removeWhere((part) => part.isEmpty);
          final place = parts.join('/');
          // Text that only could be a name is one if there is something
          // of that name. Text that is plainly a path is in the key even
          // with nothing there, in case something comes to be.
          if (_top.contains(parts.first) ||
              begins ||
              parts.length > 1 ||
              _extension.hasMatch(place)) {
            read[written] = ('$root/$place', start);
          }
        }
      }
    }
    return (reasons, read);
  }

  /// The key of the test file at [path], run with [arguments] given to the
  /// test runner. [resolve] must have been given the file first.
  ///
  /// The key is text that says what it is made of, a line for each thing,
  /// so that two keys can be compared to see what changed.
  String key(String path, {List<String> arguments = const []}) {
    final runs = used(path);
    final lines = <String>[
      for (final library in runs) 'code ${library.id} ${library.code}',
      for (final library in imported(path))
        if (!runs.contains(library)) 'outline ${library.id} ${library.outline}',
    ]..sort();

    final (reasons, read) = _reads(path);
    return [
      'What ${_id(File(path).absolute.path)} depends on, as of 1.',
      'arguments ${arguments.join(' ')}',
      _surroundings,
      for (final setting
          in {for (final library in runs) ...library.settings}.toList()..sort())
        if (!setting.startsWith('ROHD_') &&
            !_indifferent.contains(setting) &&
            Platform.environment.containsKey(setting))
          'environment $setting=${Platform.environment[setting]}',
      ...lines,
      if (reasons.isNotEmpty) ...[
        ...reasons..sort(),
        'every file ${_contents(root)}',
      ] else
        for (final MapEntry(key: place, value: (at, begins))
            in read.entries.toList()..sort((a, b) => a.key.compareTo(b.key)))
          'read $place ${_contents(at, begins: begins)}',
    ].join('\n');
  }
}

/// What each variable of a library is set to where it is declared, if it
/// cannot be set again, by name. A variable that goes through a list has
/// the list. A name that is also that of a getter
/// written out has nothing, because its value is worked out.
class _Settled extends RecursiveAstVisitor<void> {
  final Map<String, List<Expression?>> values = {};

  @override
  void visitVariableDeclaration(VariableDeclaration node) {
    values
        .putIfAbsent(node.name.lexeme, () => [])
        .add(node.isFinal || node.isConst ? node.initializer : null);
    super.visitVariableDeclaration(node);
  }

  @override
  void visitForEachPartsWithDeclaration(ForEachPartsWithDeclaration node) {
    // Each of what is gone through, which stands here for the variable.
    final variable = node.loopVariable;
    values
        .putIfAbsent(variable.name.lexeme, () => [])
        .add(variable.isFinal || variable.isConst ? node.iterable : null);
    super.visitForEachPartsWithDeclaration(node);
  }

  @override
  void visitMethodDeclaration(MethodDeclaration node) {
    if (node.isGetter) {
      values.putIfAbsent(node.name.lexeme, () => []).add(null);
    }
    super.visitMethodDeclaration(node);
  }

  @override
  void visitFunctionDeclaration(FunctionDeclaration node) {
    if (node.isGetter) {
      values.putIfAbsent(node.name.lexeme, () => []).add(null);
    }
    super.visitFunctionDeclaration(node);
  }
}

/// Where the bodies of functions are, which are no part of what a library
/// offers to those that import it.
class _Bodies extends RecursiveAstVisitor<void> {
  final List<(int, int)> ranges = [];

  @override
  void visitBlockFunctionBody(BlockFunctionBody node) =>
      ranges.add((node.offset, node.end));

  @override
  void visitExpressionFunctionBody(ExpressionFunctionBody node) =>
      ranges.add((node.offset, node.end));
}

/// The libraries whose declarations a library's code names, whether in
/// writing a name or in using an operator that is one.
class _Names extends RecursiveAstVisitor<void> {
  _Names(this.library, this.settled);

  /// The library being read.
  final Uri library;

  /// What each variable of the library that is set once is set to, by
  /// name, for as many variables as have the name. One that may be set
  /// again has nothing.
  final Map<String, List<Expression?>> settled;

  final Set<Uri> libraries = {};
  final Set<String> _reached = {};
  final Set<String> programs = {};
  final Set<String> settings = {};
  final Set<String> _written = {};

  /// Whether the library names a class through which files are reached.
  bool _files = false;

  /// The text that a path could be or begin with. The directory a program
  /// runs in is written in many places where no path is meant, so it
  /// counts only in a library that reaches files.
  Set<String> get written => _files
      ? _written
      : _written.where((text) => !_here.hasMatch(text)).toSet();

  /// The ways the library has of making a path that is not written out.
  Set<String> get finds => {..._reached, if (_files && _aboveAlone) '..'};

  bool _aboveAlone = false;

  static final _setting = RegExp(r'^[A-Z][A-Z0-9_]{2,}$');

  /// Text that could be a path within a package: names apart by `/`.
  static final _path = RegExp(r'^[\w.-]+(/[\w.-]*)*$');

  /// Text that names only the directory a program runs in.
  static final _here = RegExp(r'^\.?(/\.?)*\*?$');

  /// Text that names the directory above another: `..` as a part of a
  /// path. Alone, it is written where no path is meant, as between the
  /// ends of a range, so it needs a `/` beside it unless it is all of the
  /// text in a library that reaches files.
  static final _above = RegExp(r'/\.\.(/|$)|(^|/)\.\./');

  /// The settings that say where a program runs.
  static const _whereabouts = {'PWD', 'OLDPWD', 'INIT_CWD'};

  void _text(String value, {required bool whole}) {
    if (_above.hasMatch(value)) {
      _reached.add('..');
    }
    if (value.length < 200 &&
        _path.hasMatch(value) &&
        (whole || value.contains('/'))) {
      _written.add(whole ? value : '$value*');
    }
  }

  @override
  void visitSimpleStringLiteral(SimpleStringLiteral node) {
    // Not the address of an import, which is read as code.
    final parent = node.parent;
    if (parent is! UriBasedDirective && parent is! Configuration) {
      if (parent is! AdjacentStrings) {
        _aboveAlone = _aboveAlone || node.value == '..';
        _text(node.value, whole: true);
      } else if (parent.strings.first == node) {
        _text(node.value, whole: false);
      } else if (_above.hasMatch(node.value)) {
        _reached.add('..');
      }
    }
    if (_setting.hasMatch(node.value)) {
      settings.add(node.value);
      if (_whereabouts.contains(node.value)) {
        _reached.add(node.value);
      }
    }
    super.visitSimpleStringLiteral(node);
  }

  @override
  void visitInterpolationString(InterpolationString node) {
    final parent = node.parent;
    if (parent is StringInterpolation &&
        parent.elements.first == node &&
        parent.parent is! AdjacentStrings) {
      _text(node.value, whole: false);
    } else if (_above.hasMatch(node.value)) {
      _reached.add('..');
    }
    super.visitInterpolationString(node);
  }

  /// The programs that [expression] can name, if that can be told from
  /// what is written: text, a variable set once to such, a choice among
  /// such, or each of a list of such written out. A setting of the
  /// environment names what its value says, and the value is in the key.
  Set<String>? _named(Expression? expression, [int depth = 0]) {
    if (expression == null || depth > 8) {
      return null;
    }
    if (expression is SimpleStringLiteral) {
      return {expression.value};
    }
    if (expression is ParenthesizedExpression) {
      return _named(expression.expression, depth + 1);
    }
    if (expression is ListLiteral || expression is SetOrMapLiteral) {
      final List<Object> elements = expression is ListLiteral
          ? expression.elements
          : (expression as SetOrMapLiteral).elements;
      final all = <String>{};
      for (final element in elements) {
        final named = element is Expression ? _named(element, depth + 1) : null;
        if (named == null) {
          return null;
        }
        all.addAll(named);
      }
      return all;
    }
    Set<String>? either(Expression a, Expression b) {
      final first = _named(a, depth + 1);
      final second = _named(b, depth + 1);
      return first == null || second == null ? null : {...first, ...second};
    }

    if (expression is ConditionalExpression) {
      return either(expression.thenExpression, expression.elseExpression);
    }
    if (expression is BinaryExpression &&
        expression.operator.type == TokenType.QUESTION_QUESTION) {
      return either(expression.leftOperand, expression.rightOperand);
    }
    if (expression is IndexExpression) {
      final target = expression.realTarget;
      return target is PrefixedIdentifier &&
              target.identifier.name == 'environment' &&
              target.element?.library?.uri.toString() == 'dart:io'
          ? {}
          : null;
    }
    if (expression is Identifier) {
      final element = expression.element;
      // A variable of this library. One that is read through a getter
      // written out has nothing among [settled], which sees to that.
      final variable =
          element is LocalVariableElement || element is PropertyAccessorElement;
      if (!variable || element!.library?.uri != library) {
        return null;
      }
      final name = expression is PrefixedIdentifier
          ? expression.identifier.name
          : expression.name;
      final values = settled[name];
      if (values == null) {
        return null;
      }
      final all = <String>{};
      for (final value in values) {
        final named = _named(value, depth + 1);
        if (named == null) {
          return null;
        }
        all.addAll(named);
      }
      return all;
    }
    return null;
  }

  /// The members of `dart:io` from which a path can be made that is not
  /// written out, by class.
  static const _finding = {
    'Directory': {'current', ..._climbing},
    'Platform': {'script', 'resolvedExecutable', 'executable', 'packageConfig'},
    'FileSystemEntity': _climbing,
    'File': _climbing,
    'Link': _climbing,
  };
  static const _climbing = {
    'parent', 'resolveSymbolicLinks', 'resolveSymbolicLinksSync' //
  };

  void _note(Element? element) {
    final library = element?.library;
    if (library == null) {
      return;
    }
    final enclosing =
        element is InterfaceElement ? element : element!.enclosingElement;
    final owner = enclosing is InterfaceElement ? enclosing.name : null;
    final name = element!.name;
    if (!library.uri.isScheme('dart')) {
      libraries.add(library.uri);
    } else if (const {'mirrors', 'ffi'}.contains(library.uri.path)) {
      // Code and libraries reached other than by naming them.
      _reached.add('dart:${library.uri.path}');
    } else if (library.uri.path == 'isolate') {
      if (const {
        'spawnUri', 'resolvePackageUri', 'resolvePackageUriSync', //
        'packageConfig', 'packageConfigSync'
      }.contains(name)) {
        _reached.add('Isolate.$name');
      }
    } else if (library.uri.path == 'core') {
      if (owner == 'Uri' && name == 'base') {
        _reached.add('Uri.base');
      }
    } else if (library.uri.path == 'io') {
      if (const {'File', 'Directory', 'Link', 'FileSystemEntity', 'Process'}
          .contains(owner)) {
        _files = true;
      }
      if (_finding[owner]?.contains(name) ?? false) {
        _reached.add('$owner.$name');
      }
    }
  }

  static const _starting = {'run', 'runSync', 'start'};

  @override
  void visitSimpleIdentifier(SimpleIdentifier node) {
    final element = node.element;
    _note(element);
    final owner = element?.enclosingElement;
    if (element?.library?.uri.toString() == 'dart:io' &&
        owner is InterfaceElement &&
        owner.name == 'Process' &&
        _starting.contains(element!.name)) {
      // A program is run, and which one matters. One that cannot be told
      // may be any.
      final parent = node.parent;
      final Object? first = parent is MethodInvocation &&
              parent.methodName == node &&
              parent.argumentList.arguments.isNotEmpty
          ? parent.argumentList.arguments.first
          : null;
      final named = first is Expression ? _named(first) : null;
      if (named == null) {
        _reached.add('Process.${element.name}');
      } else {
        programs.addAll(named);
      }
    }
    super.visitSimpleIdentifier(node);
  }

  @override
  void visitNamedType(NamedType node) {
    _note(node.element);
    super.visitNamedType(node);
  }

  @override
  void visitBinaryExpression(BinaryExpression node) {
    _note(node.element);
    super.visitBinaryExpression(node);
  }

  @override
  void visitIndexExpression(IndexExpression node) {
    _note(node.element);
    super.visitIndexExpression(node);
  }

  @override
  void visitPrefixExpression(PrefixExpression node) {
    _note(node.element);
    _note(node.readElement);
    _note(node.writeElement);
    super.visitPrefixExpression(node);
  }

  @override
  void visitPostfixExpression(PostfixExpression node) {
    _note(node.element);
    _note(node.readElement);
    _note(node.writeElement);
    super.visitPostfixExpression(node);
  }

  @override
  void visitAssignmentExpression(AssignmentExpression node) {
    _note(node.element);
    _note(node.readElement);
    _note(node.writeElement);
    super.visitAssignmentExpression(node);
  }

  @override
  void visitConstructorName(ConstructorName node) {
    _note(node.element);
    super.visitConstructorName(node);
  }

  @override
  void visitRedirectingConstructorInvocation(
      RedirectingConstructorInvocation node) {
    _note(node.element);
    super.visitRedirectingConstructorInvocation(node);
  }

  @override
  void visitSuperConstructorInvocation(SuperConstructorInvocation node) {
    _note(node.element);
    super.visitSuperConstructorInvocation(node);
  }

  @override
  void visitFunctionExpressionInvocation(FunctionExpressionInvocation node) {
    _note(node.element);
    super.visitFunctionExpressionInvocation(node);
  }

  @override
  void visitImplicitCallReference(ImplicitCallReference node) {
    _note(node.element);
    super.visitImplicitCallReference(node);
  }

  @override
  void visitExtensionOverride(ExtensionOverride node) {
    _note(node.element);
    super.visitExtensionOverride(node);
  }

  @override
  void visitPatternField(PatternField node) {
    _note(node.element);
    super.visitPatternField(node);
  }
}

/// The files and directories that the run [trace] is of opened to read,
/// and the programs it started, each by its full path, with [root] being
/// where the run began. Left out are those that the compiler of the test
/// opened, and those opened only to write.
///
/// [trace] is what `strace -f -y` writes of `openat`, `execve`, `clone` and
/// the like: each line begins with the thread it is of, and a thread is of
/// the program that the thread it came from was of until it starts another.
Set<String> openedIn(List<String> trace, String root) {
  final opened = RegExp(r' = \d+<([^>]+)>$');
  final started = RegExp(r'^\d+ execve\("([^"]+)"');
  final spawned =
      RegExp(r'^(\d+) (?:<\.\.\. )?(?:clone3?|v?fork)[( ].* = (\d+)$');
  final from = <String, String>{};
  final compiles = <String>{};
  for (final line in trace) {
    final spawn = spawned.firstMatch(line);
    if (spawn != null) {
      from[spawn.group(2)!] = spawn.group(1)!;
    } else if (started.hasMatch(line) &&
        line.contains('frontend_server') &&
        !line.contains(' = -1 ')) {
      compiles.add(line.substring(0, line.indexOf(' ')));
    }
  }
  bool compiling(String thread) {
    String? at = thread;
    for (var depth = 0; at != null && depth < 64; depth++) {
      if (compiles.contains(at)) {
        return true;
      }
      at = from[at];
    }
    return false;
  }

  final paths = <String>{};
  for (final line in trace) {
    final path = opened.firstMatch(line)?.group(1) ??
        (line.endsWith(' = 0') ? started.firstMatch(line)?.group(1) : null);
    if (path != null &&
        !line.contains('O_WRONLY') &&
        !compiling(line.substring(0, line.indexOf(' ')))) {
      paths.add(path.startsWith('/') ? path : '$root/$path');
    }
  }
  return paths;
}

/// Runs each of [files] by itself under `strace`, [jobs] at a time, and
/// gives each source that a run opened and that its key leaves out, and
/// each directory of sources that a run listed outside the places its key
/// names, with each file that did not pass. [arguments] go to the test
/// runner. A source is a file that the version control keeps, in the
/// package or in a package beside it.
///
/// Everything the test starts is watched: the simulators, the compilers
/// and Lean as well as the test. What compiles the test is not: it reads
/// the code, which [checkCoverage] is for, and the code of the test file
/// compiled before. A test file whose key holds every file is not run,
/// there being nothing to find.
///
/// This checks what the keys take on trust about files, as [checkCoverage]
/// does about code, and as far as the tests go: what a test would read
/// under conditions that did not arise is not seen.
Future<List<String>> checkReads(TestSources sources, List<String> files,
    {List<String> arguments = const [],
    int jobs = 1,
    void Function(String progress)? log}) async {
  await sources.resolve(files);
  final root = sources.root;
  final homes = {
    root,
    for (final package in sources._packages.values)
      package.substring(0, package.length - (package.endsWith('/lib/') ? 5 : 1))
  };
  final all = {
    for (final home in homes)
      for (final source in sources._sources(home)) '$home/$source'
  };
  final holding = <String>{};
  for (final source in all) {
    var directory = File(source).parent.path;
    while (holding.add(directory) && !homes.contains(directory)) {
      directory = Directory(directory).parent.path;
    }
  }
  // What the test runner and the package manager read of a package, which
  // is settled in the list of packages that every key holds.
  const itsOwn = {
    'pubspec.yaml', 'pubspec.lock', 'pubspec_overrides.yaml', //
    'dart_test.yaml', 'analysis_options.yaml',
  };
  final scratch = Directory.systemTemp.createTempSync('affected_reads_');
  final amiss = <String>[];
  final pending = [
    for (final file in files)
      if (sources._reads(file).$1.isEmpty) file
  ];

  Future<void> next() async {
    while (pending.isNotEmpty) {
      final file = pending.removeAt(0);
      final id = file.substring(root.length + 1);
      final places = sources._reads(file).$2.values;
      final keyed = <String>{
        for (final library in sources.imported(file)) ...[
          library.path,
          ...library.partFiles
        ]
      };
      final trace = File('${scratch.path}/${id.hashCode}.txt');
      final watch = Stopwatch()..start();
      final ProcessResult run;
      try {
        run = await Process.run(
            'strace',
            [
              '-f', '-qq', '-y', '--seccomp-bpf', '-s', '1024', '-e', //
              'trace=openat,open,execve,clone,clone3,fork,vfork', '-e',
              'signal=none', '-o', trace.path, Platform.resolvedExecutable,
              'test', ...arguments, id
            ],
            workingDirectory: root);
      } on ProcessException {
        throw StateError('strace is needed to see what a test reads.');
      }
      final found = <String>{};
      if (run.exitCode != 0) {
        found.add('$id did not pass.');
      }
      final paths = openedIn(trace.readAsLinesSync(), root);
      trace.deleteSync();
      for (final path in paths) {
        bool within((String, String) place) =>
            path == place.$1 || path.startsWith('${place.$1}/${place.$2}');
        final name =
            path.startsWith('$root/') ? path.substring(root.length + 1) : path;
        if (all.contains(path)) {
          if (!keyed.contains(path) &&
              !itsOwn.contains(path.split('/').last) &&
              !places.any(within)) {
            found.add('$id read $name, which its key leaves out.');
          }
        } else if (holding.contains(path) &&
            !places.any((place) =>
                path == place.$1 || path.startsWith('${place.$1}/'))) {
          found.add('$id listed $name, which its key does not name.');
        }
      }
      amiss.addAll(found);
      log?.call('$id: ${(watch.elapsedMilliseconds / 1000).toStringAsFixed(1)} '
          's${found.isEmpty ? '' : ', ${found.length} findings'}');
    }
  }

  try {
    await Future.wait([for (var job = 0; job < jobs; job++) next()]);
  } finally {
    scratch.deleteSync(recursive: true);
  }
  return amiss..sort();
}

/// The test files at or under each of [paths], within the package at
/// [root], in order.
List<String> testFiles(String root, List<String> paths) => [
      for (final path in paths.isEmpty ? ['test'] : paths)
        if (FileSystemEntity.isDirectorySync('$root/$path'))
          ...Directory('$root/$path')
              .listSync(recursive: true)
              .whereType<File>()
              .map((file) => file.path)
              .where((file) => file.endsWith('_test.dart'))
        else
          '$root/$path'
    ]..sort();

/// Which test files passed, by path, as the test runner reported in the
/// file at [report] with its `json` reporter. A file passed if it was
/// loaded and none of its tests failed.
Map<String, bool> passedFiles(String report) {
  final suites = <int, String>{};
  final tests = <int, int>{};
  final passed = <String, bool>{};
  for (final line in File(report).readAsLinesSync()) {
    final Map<String, dynamic> event;
    try {
      event = jsonDecode(line) as Map<String, dynamic>;
    } on FormatException {
      continue;
    }
    switch (event['type']) {
      case 'suite':
        final suite = event['suite'] as Map<String, dynamic>;
        suites[suite['id'] as int] = suite['path'] as String;
        passed[suite['path'] as String] = true;
      case 'testStart':
        final test = event['test'] as Map<String, dynamic>;
        tests[test['id'] as int] = test['suiteID'] as int;
      case 'testDone':
        if (event['result'] != 'success') {
          passed[suites[tests[event['testID']]]!] = false;
        }
    }
  }
  return passed;
}

/// The lines of the constant constructors in the file at [path]. Such a
/// constructor is evaluated when a program is compiled, and is counted as
/// having run in every program that holds its library, whether or not
/// anything there asked for it.
Set<int> _constantLines(String path) {
  final unit = parseString(
          content: File(path).readAsStringSync(),
          path: path,
          throwIfDiagnostics: false)
      .unit;
  final constructors = _ConstantConstructors();
  unit.accept(constructors);
  return {
    for (final (start, end) in constructors.ranges)
      for (var line = unit.lineInfo.getLocation(start).lineNumber;
          line <= unit.lineInfo.getLocation(end).lineNumber;
          line++)
        line
  };
}

class _ConstantConstructors extends RecursiveAstVisitor<void> {
  final List<(int, int)> ranges = [];

  @override
  void visitConstructorDeclaration(ConstructorDeclaration node) {
    if (node.constKeyword != null) {
      ranges.add((node.offset, node.end));
    }
  }

  @override
  void visitEnumDeclaration(EnumDeclaration node) =>
      // The values of an enumeration are constants too.
      ranges.add((node.offset, node.end));
}

/// Checks the keys against what ran: the coverage that `dart test
/// --coverage=DIRECTORY` wrote for each test file must show no line run in
/// a source that the file's key leaves out. Returns what it found amiss,
/// which is nothing if the keys hold.
Future<List<String>> checkCoverage(
    TestSources sources, String directory, List<String> files) async {
  await sources.resolve(files);
  final amiss = <String>[];
  final constantLines = <String, Set<int>>{};
  for (final file in files) {
    final id = file.substring(sources.root.length + 1);
    final coverage = File('$directory/$id.vm.json');
    if (!coverage.existsSync()) {
      continue;
    }
    final keyed = {
      for (final library in sources.used(file)) ...[
        library.id,
        ...library.parts
      ]
    };
    final ran = jsonDecode(coverage.readAsStringSync()) as Map<String, dynamic>;
    for (final script
        in (ran['coverage'] as List).cast<Map<String, dynamic>>()) {
      // Only a source that is read here can be in a key: not the program
      // that the test runner writes, nor a package known by its version.
      final path = sources._resolve(script['source'] as String, file);
      if (path == null || keyed.contains(sources._id(path))) {
        continue;
      }
      final constant = constantLines[path] ??= _constantLines(path);
      final hits = (script['hits'] as List).cast<int>();
      var run = false;
      for (var index = 0; index < hits.length; index += 2) {
        run = run || (hits[index + 1] > 0 && !constant.contains(hits[index]));
      }
      if (run) {
        amiss.add('$id ran ${sources._id(path)}, which its key leaves out.');
      }
    }
  }
  return amiss;
}

/// Usage: `dart run tool/validation/affected_tests.dart [options] [PATH ...]
/// [-- ARGUMENT ...]`
///
/// Runs the test files at or under each `PATH` (by default `test`) that
/// have not passed as they and what they depend on now are, and remembers
/// those that pass. Anything after `--` is given to `dart test`.
///
/// - `--list`: only say which files would be run.
/// - `--why FILE`: write the key of one test file, to compare with another.
/// - `--free`: write the test files whose keys hold every file of the
///   package, each with the libraries that are the reason.
/// - `--check-coverage DIRECTORY`: check the keys against the coverage that
///   `dart test --coverage=DIRECTORY` collected.
/// - `--check-reads`: run each test file by itself under `strace` and check
///   the keys against the files that each run opened.
///
/// A library of this package that reaches files or processes only as its
/// callers direct is named in `tool/validation/affected_tests.json`, under
/// `contained`, by its path, with the directories it reads by a convention
/// of its own.
///
/// This file is kept the same in ROHD and in each package that uses it.
Future<void> main(List<String> arguments) async {
  var list = false;
  var free = false;
  var reads = false;
  String? why;
  String? coverage;
  final settings = File('tool/validation/affected_tests.json');
  final contained = <String, List<String>>{
    if (settings.existsSync())
      for (final entry in ((jsonDecode(settings.readAsStringSync())
              as Map<String, dynamic>)['contained'] as Map<String, dynamic>)
          .entries)
        entry.key: (entry.value as List).cast<String>()
  };
  final paths = <String>[];
  var passedOn = <String>[];
  for (var index = 0; index < arguments.length; index++) {
    switch (arguments[index]) {
      case '--list':
        list = true;
      case '--free':
        free = true;
      case '--why':
        why = arguments[++index];
      case '--check-coverage':
        coverage = arguments[++index];
      case '--check-reads':
        reads = true;
      case '--':
        passedOn = arguments.sublist(index + 1);
        index = arguments.length;
      default:
        paths.add(arguments[index]);
    }
  }

  final watch = Stopwatch()..start();
  final sources = TestSources(Directory.current.path, contained: contained);
  final files = testFiles(sources.root, why == null ? paths : [why]);
  if (coverage != null) {
    final amiss = await checkCoverage(sources, coverage, files);
    amiss.forEach(stdout.writeln);
    stdout.writeln(amiss.isEmpty
        ? 'No test ran a source that its key leaves out.'
        : '${amiss.length} sources ran that a key leaves out.');
    exit(amiss.isEmpty ? 0 : 1);
  }
  if (reads) {
    final amiss = await checkReads(sources, files,
        arguments: passedOn, log: stderr.writeln);
    amiss.forEach(stdout.writeln);
    stdout.writeln(amiss.isEmpty
        ? 'No test read a source that its key leaves out.'
        : '${amiss.length} findings.');
    exit(amiss.isEmpty ? 0 : 1);
  }
  final resolved = await sources.resolve(files);
  if (why != null) {
    stdout.writeln(sources.key(files.single, arguments: passedOn));
    exit(0);
  }
  if (free) {
    for (final file in files) {
      for (final line in sources.key(file).split('\n')) {
        if (line.startsWith('reaches ')) {
          stdout.writeln('${file.substring(sources.root.length + 1)} $line');
        }
      }
    }
    exit(0);
  }

  // What is remembered of a test file is that it passed with a certain
  // key, which is long, so by what identifies the key.
  final store = ResultStore('test');
  final keys = {
    for (final file in files)
      file: 'The test file ${file.substring(sources.root.length + 1)} passed '
          'with the key ${_hash(sources.key(file, arguments: passedOn))}.'
  };
  final affected = [
    for (final file in files)
      if (store.lookup(keys[file]!) == null)
        file.substring(sources.root.length + 1)
  ];
  stderr.writeln('${files.length} test files, ${sources.libraries.length} '
      'sources read and $resolved resolved in '
      '${(watch.elapsedMilliseconds / 1000).toStringAsFixed(1)} s: '
      '${affected.length} to run, ${files.length - affected.length} known to '
      'pass as they are.');
  if (list) {
    affected.forEach(stdout.writeln);
    exit(0);
  }
  if (affected.isEmpty) {
    exit(0);
  }

  final report = File('${Directory.systemTemp.createTempSync('affected_').path}'
      '/report.json');
  final process = await Process.start(
      Platform.resolvedExecutable,
      [
        'test',
        '--file-reporter',
        'json:${report.path}',
        ...passedOn,
        ...affected
      ],
      mode: ProcessStartMode.inheritStdio);
  final code = await process.exitCode;
  if (report.existsSync()) {
    final passed = passedFiles(report.path);
    for (final file in files) {
      // A file that a run without failures did not load was left out by
      // the arguments, which are in its key.
      if (passed[file.substring(sources.root.length + 1)] ?? code == 0) {
        store.record(keys[file]!);
      }
    }
    report.parent.deleteSync(recursive: true);
  }
  exit(code);
}
