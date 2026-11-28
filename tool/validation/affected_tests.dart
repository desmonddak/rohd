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

  /// The libraries one of which it imports or exports, depending on where
  /// the program runs, by path. The names in its code are resolved to one
  /// of them and the program may run another, so it counts as naming all.
  final Set<String> alternatives = {};

  /// The libraries with a declaration that its code names, by id. This is
  /// known only once it has been resolved.
  Set<String>? uses;

  /// The classes of `dart:io` that reach files, processes or the network
  /// and that its code names.
  Set<String> touches = {};

  /// The text written out in its code that could be a path.
  Set<String> paths = {};

  /// The text written out in its code that could be the name of a setting
  /// in the environment.
  Set<String> settings = {};

  SourceLibrary._(this.path, this.id);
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
/// - the files that a test can read. A file is read through a path, and a
///   path comes from somewhere:
///   - written out in the code, in which case the file or directory it
///     names is in the key;
///   - made with `dart:io`, by code that is not trusted to keep to what it
///     is given, in which case every file of the package is in the key
///     and the test is run again after any change at all;
///   - made by a trusted library ([trusted], [contained]) by a convention
///     of its own, in which case the directories it reads by convention
///     are in the key.
///
/// Comments and layout are in none of it.
///
/// What is trusted is taken on trust: that a library of ROHD opens a file
/// of the package only if a caller names it or its own convention does.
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

  /// The classes of `dart:io` through which a file, a process or the
  /// network is reached.
  static const _reaching = {
    'File', 'Directory', 'Link', 'FileSystemEntity', 'RandomAccessFile', //
    'Process', 'Socket', 'RawSocket', 'ServerSocket', 'HttpClient',
    'HttpServer',
  };

  /// What ROHD's libraries read by convention: the Lean libraries read the
  /// hand-written Lean sources. The rest run the tools that every key
  /// names, keep records that change no result, and read and write what
  /// their callers name.
  static const rohdContained = <String, List<String>>{
    'package:rohd/src/formal/lean_engine.dart': ['lean'],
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

  /// Settings in the environment that change no result: where records are
  /// kept and how much is done at once, and where programs are looked for,
  /// which matters only through the tools found.
  static const _indifferent = {
    'ROHD_CACHE', 'ROHD_IGNORE_CACHE', 'ROHD_LEAN_WORKERS', 'PATH', 'HOME', //
    'USERPROFILE', 'XDG_CACHE_HOME',
  };

  /// The sources of the package at [root], whose packages have been
  /// resolved (`dart pub get`). [contained] adds to [rohdContained].
  TestSources(String root,
      {this.trusted = const {'rohd'},
      Map<String, List<String>> contained = const {}})
      : root = Directory(root).absolute.path,
        contained = {...rohdContained, ...contained} {
    final file = File('${this.root}/.dart_tool/package_config.json');
    final configuration =
        jsonDecode(file.readAsStringSync()) as Map<String, dynamic>;
    final others = <String>[];
    for (final package
        in (configuration['packages'] as List).cast<Map<String, dynamic>>()) {
      final address = package['rootUri'] as String;
      others.add('${package['name']} $address');
      // A package named by a relative address is beside this one, and may
      // be edited. Any other is fetched, and is what its version says.
      if (!address.contains(':')) {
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
      final text = 'What a library names, as of 4.\n'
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
      final names = _Names();
      for (final unit in result.units) {
        unit.unit.accept(names);
      }
      library
        ..uses = {
          for (final uri in names.libraries)
            if (session.uriConverter.uriToPath(uri) case final path?) _id(path)
        }
        ..touches = names.reached
        ..paths = names.paths
        ..settings = names.settings;
      store.record(entry.value,
          output: jsonEncode({
            'uses': library.uses!.toList()..sort(),
            'touches': library.touches.toList()..sort(),
            'paths': library.paths.toList()..sort(),
            'settings': library.settings.toList()..sort()
          }));
    }
    return unknown.length;
  }

  final Map<String, String> _directories = {};

  /// Identifies the contents of the file or directory at [path], apart
  /// from what tools leave in a directory.
  String _contents(String path) => _directories[path] ??= () {
        if (FileSystemEntity.isFileSync(path)) {
          return sha256.convert(File(path).readAsBytesSync()).toString();
        }
        final directory = Directory(path);
        if (!directory.existsSync()) {
          return 'absent';
        }
        final files = directory
            .listSync(recursive: true, followLinks: false)
            .whereType<File>()
            .where((file) => !RegExp(r'/(\.[^/]+|build|tmp_test|coverage|'
                    'node_modules)/')
                .hasMatch(file.path.substring(path.length)))
            .toList()
          ..sort((a, b) => a.path.compareTo(b.path));
        return sha256.convert([
          for (final file in files) ...[
            ...utf8.encode(file.path.substring(path.length)),
            ...file.readAsBytesSync()
          ]
        ]).toString();
      }();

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

    // What can be read: the places that a trusted library reads by its
    // own convention and the places written out in the rest, each by what
    // to call it, and everything if a path is made by code that is not
    // trusted.
    final read = <String, String>{};
    var free = false;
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
          read['$package $directory'.trim()] = '$home$directory';
          read[directory] = '$root/$directory';
        }
      } else if (!trusted.contains(package.replaceFirst('package:', ''))) {
        free = free || library.touches.isNotEmpty;
        for (final written in library.paths) {
          for (final place in {
            '$root/$written',
            File(library.path).parent.uri.resolve(written).toFilePath()
          }) {
            if (place.startsWith('$root/') &&
                FileSystemEntity.typeSync(place) !=
                    FileSystemEntityType.notFound) {
              read[place.substring(root.length + 1)] = place;
            }
          }
        }
      }
    }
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
      if (free)
        'every file ${_contents(root)}'
      else
        for (final place in read.keys.toList()..sort())
          'read $place ${_contents(read[place]!)}',
    ].join('\n');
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
  final Set<Uri> libraries = {};
  final Set<String> reached = {};
  final Set<String> paths = {};
  final Set<String> settings = {};

  static final _setting = RegExp(r'^[A-Z][A-Z0-9_]{2,}$');

  /// Text that could be a path within a package: with a directory or an
  /// extension, and nothing a path would not have.
  static final _path = RegExp(r'^[\w.-]+(/[\w.-]+)+/?$|^[\w-]+\.\w{1,8}$');

  @override
  void visitSimpleStringLiteral(SimpleStringLiteral node) {
    // Not the address of an import, which is read as code.
    final parent = node.parent;
    if (parent is! UriBasedDirective &&
        parent is! Configuration &&
        node.value.length < 200 &&
        _path.hasMatch(node.value)) {
      paths.add(node.value);
    }
    if (_setting.hasMatch(node.value)) {
      settings.add(node.value);
    }
    super.visitSimpleStringLiteral(node);
  }

  void _note(Element? element) {
    final library = element?.library;
    if (library == null) {
      return;
    }
    if (!library.uri.isScheme('dart')) {
      libraries.add(library.uri);
    } else if (const {'mirrors', 'ffi'}.contains(library.uri.path) ||
        (library.uri.path == 'isolate' && element!.name == 'spawnUri')) {
      // Code and libraries reached other than by naming them.
      reached.add('dart:${library.uri.path}');
    } else if (library.uri.path == 'io') {
      final enclosing =
          element is InterfaceElement ? element : element!.enclosingElement;
      final name = enclosing is InterfaceElement ? enclosing.name : null;
      if (TestSources._reaching.contains(name)) {
        reached.add(name!);
      } else if (name == 'Platform' &&
          const {'script', 'resolvedExecutable', 'packageConfig'}
              .contains(element!.name)) {
        // Where the program is, from which a path can be made.
        reached.add('Platform.${element.name}');
      }
    }
  }

  @override
  void visitSimpleIdentifier(SimpleIdentifier node) {
    _note(node.element);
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
/// - `--check-coverage DIRECTORY`: check the keys against the coverage that
///   `dart test --coverage=DIRECTORY` collected.
///
/// A library of this package that reaches files or processes only as its
/// callers direct is named in `tool/validation/affected_tests.json`, under
/// `contained`, by its path, with the directories it reads by a convention
/// of its own.
///
/// This file is kept the same in ROHD and in each package that uses it.
Future<void> main(List<String> arguments) async {
  var list = false;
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
      case '--why':
        why = arguments[++index];
      case '--check-coverage':
        coverage = arguments[++index];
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
  final resolved = await sources.resolve(files);
  if (why != null) {
    stdout.writeln(sources.key(files.single, arguments: passedOn));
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
