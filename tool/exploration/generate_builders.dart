// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// generate_builders.dart
// Reads the source of a package and writes, for each of its classes of
// module, how to build one with made-up arguments.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:io';

import 'package:analyzer/dart/analysis/analysis_context_collection.dart';
import 'package:analyzer/dart/analysis/results.dart';
import 'package:analyzer/dart/element/element.dart';
import 'package:analyzer/dart/element/nullability_suffix.dart';
import 'package:analyzer/dart/element/type.dart';
import 'package:analyzer/dart/element/type_system.dart';

/// An argument that cannot be made up, and the parameter it is for.
class _Obstacle implements Exception {
  final String obstacle;
  final String path;
  _Obstacle(this.obstacle, this.path);
}

/// Writes a `ModuleSignature` for each class of module declared in some
/// libraries, from the signatures of their constructors as the analyzer
/// resolves them.
///
/// Everything is decided from the types: which constructor to call, what
/// to make for each parameter, which parameters may be left out and what
/// their defaults are, and what cannot be made up at all. A parameter that
/// is a function is given the constructors that fit it, where there are
/// any; an operator, where it takes signals and gives one; and where it
/// takes nothing, a function that makes up what it returns.
class BuilderGenerator {
  /// The file the signatures will be written to, which decides how a
  /// library that is not in a package is imported.
  final String output;

  /// The name of the variable that holds the signatures.
  final String variable;

  final List<LibraryElement> _libraries = [];

  /// The prefix under which each library is imported, by how it is
  /// imported.
  final Map<String, String> _imports = {};

  /// Every class that might be what a function parameter asks for.
  late final List<ClassElement> _classes = [
    for (final library in _libraries)
      for (final declared in library.classes)
        if (declared.isPublic) declared
  ]..sort((a, b) => a.name!.compareTo(b.name!));

  var _indexes = 0;

  /// A generator of signatures to be written to [output] in [variable].
  BuilderGenerator({required this.output, this.variable = 'signatures'});

  /// The Dart files in or at [paths], apart from those whose path contains
  /// one of [exclude], in order.
  static List<String> sources(List<String> paths,
          {List<String> exclude = const []}) =>
      [
        for (final path in paths)
          if (FileSystemEntity.isDirectorySync(path))
            ...Directory(path)
                .listSync(recursive: true)
                .whereType<File>()
                .map((file) => file.absolute.path)
          else
            File(path).absolute.path
      ]
          .where(
              (path) => path.endsWith('.dart') && !exclude.any(path.contains))
          .toList()
        ..sort();

  /// Reads the libraries in the Dart files [files], which are at or under
  /// [roots] if that is given: a few directories are quicker to set up
  /// than many files.
  Future<void> read(List<String> files, {List<String>? roots}) async {
    final collection = AnalysisContextCollection(includedPaths: [
      for (final root in roots ?? files)
        if (FileSystemEntity.isDirectorySync(root))
          Directory(root).absolute.path
        else
          File(root).absolute.path
    ]);
    for (final file in files) {
      final session = collection.contextFor(file).currentSession;
      final uri = session.uriConverter.pathToUri(file);
      final result = await session.getLibraryByUri('$uri');
      // A file that is a part of a library is read with its library.
      if (result is LibraryElementResult) {
        _libraries.add(result.element);
      }
    }
  }

  static bool _isRohd(DartType type, String name) =>
      type is InterfaceType &&
      type.element.name == name &&
      '${type.element.library.uri}'.startsWith('package:rohd/');

  static bool _extendsRohd(InterfaceElement element, String name) =>
      element.allSupertypes.any((type) => _isRohd(type, name));

  static bool _inCore(InterfaceType type, String name) =>
      type.element.name == name && type.element.library.uri.isScheme('dart');

  static bool _packedCodec(InterfaceType type) =>
      _isRohd(type, 'LogicValueCodec') &&
      (type.typeArguments.single is DynamicType ||
          _isRohd(type.typeArguments.single, 'LogicValue'));

  String _identityCodec(InterfaceType type) =>
      '${_type(type).split('<').first}.logicValue';

  /// How [library] is imported from [output].
  String _address(LibraryElement library) {
    final uri = library.uri;
    if (!uri.isScheme('file')) {
      return '$uri';
    }
    final from = File(output)
        .absolute
        .parent
        .uri
        .pathSegments
        .where((segment) => segment.isNotEmpty)
        .toList();
    final to = uri.pathSegments.toList();
    var shared = 0;
    while (shared < from.length &&
        shared < to.length - 1 &&
        from[shared] == to[shared]) {
      shared++;
    }
    return [
      for (var up = shared; up < from.length; up++) '..',
      ...to.skip(shared)
    ].join('/');
  }

  /// [type] as it is written in the generated file, with each type
  /// parameter taken to be what it is bounded by.
  String _type(DartType type) {
    if (type is TypeParameterType) {
      return _type(type.bound);
    }
    if (type is InterfaceType) {
      final library = type.element.library;
      final name = library.uri.isScheme('dart') && library.uri.path == 'core'
          ? type.element.name!
          : '${_imports.putIfAbsent(_address(library), () => 'lib'
              '${_imports.length}')}.${type.element.name}';
      return type.typeArguments.isEmpty
          ? name
          : '$name<${type.typeArguments.map(_type).join(', ')}>';
    }
    return 'dynamic';
  }

  /// The parameters of every module that say what it is called, which
  /// change nothing that it is.
  static const _naming = {
    'name',
    'definitionName',
    'reserveName',
    'reserveDefinitionName'
  };

  /// A clock or reset, which is given if it can be.
  static final _clockOrReset =
      RegExp('^(clk|clock|reset|rst)', caseSensitive: false);

  /// The constructor to call for [type]: of those that are public, the
  /// unnamed one or else the first, leaving a deprecated one for when
  /// there is no other. An abstract class is made by a factory.
  static ConstructorElement? _constructor(InterfaceType type) {
    final element = type.element;
    final abstract = element is! ClassElement || element.isAbstract;
    final public = <ConstructorElement>[
      for (final constructor in type.constructors)
        if (constructor.isPublic && (!abstract || constructor.isFactory))
          constructor
    ];
    final current = [
      for (final constructor in public)
        if (!constructor.metadata.hasDeprecated) constructor
    ];
    final constructors = current.isEmpty ? public : current;
    if (constructors.isEmpty) {
      return null;
    }
    return constructors.firstWhere((constructor) => constructor.name == 'new',
        orElse: () => constructors.first);
  }

  /// A call of a constructor of [type], which is reached in the signature
  /// by [path] and is [depth] classes below the module.
  String _instance(
      InterfaceType type, String path, int depth, TypeSystem types) {
    final constructor = _constructor(type);
    if (constructor == null) {
      final element = type.element;
      throw _Obstacle(
          element is ClassElement && element.isAbstract
              ? 'an abstract class (${element.name})'
              : 'no public constructor (${element.name})',
          path);
    }
    final arguments = <String>[];
    for (final parameter in constructor.formalParameters) {
      final name = parameter.name!;
      final at = path.isEmpty ? name : '$path.$name';
      if (parameter.isRequiredPositional || parameter.isRequiredNamed) {
        final value = _make(parameter.type, at, "'$name'", depth, types);
        arguments.add(parameter.isNamed ? '$name: $value' : value);
      } else if (parameter.isNamed && !_naming.contains(name)) {
        // The optional positional parameters after one left out must be
        // left out too, so all are.
        final value = _optional(parameter, at, depth, types);
        if (value != null) {
          arguments.add('$name: $value');
        }
      }
    }
    return '${_type(type)}'
        '${constructor.name == 'new' ? '' : '.${constructor.name}'}'
        '(${arguments.join(', ')})';
  }

  /// The argument for a named [parameter] that may be left out, or null to
  /// leave it out.
  String? _optional(FormalParameterElement parameter, String path, int depth,
      TypeSystem types) {
    final type = parameter.type;
    if (type is! InterfaceType) {
      return null;
    }
    if (parameter.hasDefaultValue) {
      final written = parameter.computeConstantValue();
      if (written == null) {
        return null;
      }
      if (type.isDartCoreBool && written.toBoolValue() != null) {
        return "a.toggle('$path', base: ${written.toBoolValue()})";
      }
      if (type.isDartCoreInt && written.toIntValue() != null) {
        return "a.number('$path', base: ${written.toIntValue()})";
      }
      final constant = written.variable?.name;
      if (type.element is EnumElement && constant != null) {
        return "a.choice('$path', ${_type(type)}.values, "
            'base: ${_type(type)}.$constant)';
      }
      return null;
    }
    // Bounds inference gives an unconstrained value type `dynamic`, so
    // typed arrays cannot select the packed codec by type on their own.
    if (_packedCodec(type) && type.typeArguments.single is DynamicType) {
      return _identityCodec(type);
    }
    // Without a default it may be null: a signal or a number that the
    // module does without unless it is given.
    if (!_isRohd(type, 'Logic') &&
        !_extendsRohd(type.element, 'Logic') &&
        !type.isDartCoreInt &&
        !_inCore(type, 'BigInt')) {
      return null;
    }
    final String made;
    try {
      made = _make(type, path, "'${parameter.name}'", depth, types);
    } on _Obstacle {
      return null;
    }
    return _clockOrReset.hasMatch(parameter.name!)
        ? made
        : "a.given('$path') ? $made : null";
  }

  /// An expression that makes up a value of [type] for a parameter reached
  /// in the signature by [path]. [name] is an expression for what to call
  /// a signal made for it.
  String _make(
      DartType type, String path, String name, int depth, TypeSystem types) {
    if (type is FunctionType) {
      return _function(type, path, depth, types);
    }
    if (type is TypeParameterType) {
      return _make(type.bound, path, name, depth, types);
    }
    if (type is DynamicType) {
      return "a.signal('$path', $name)";
    }
    if (type is! InterfaceType) {
      throw _Obstacle(
          'a type that cannot be made up (${type.getDisplayString()})', path);
    }
    if (type.isDartCoreInt) {
      return "a.number('$path')";
    }
    if (type.isDartCoreBool) {
      return "a.toggle('$path')";
    }
    if (type.isDartCoreString) {
      return name;
    }
    if (_inCore(type, 'BigInt')) {
      return "a.big('$path')";
    }
    if (type.isDartCoreObject || _isRohd(type, 'Logic')) {
      return "a.signal('$path', $name)";
    }
    if (_packedCodec(type)) {
      return _identityCodec(type);
    }
    if (type.isDartCoreList || type.isDartCoreIterable) {
      final element = type.typeArguments.first;
      final index = 'i${_indexes++}';
      // Each element is called after the list, with its index.
      final each = "${name.substring(0, name.length - 1)}\$$index'";
      return "a.list<${_type(element)}>('$path', ($index) => "
          "${_make(element, '$path[]', each, depth, types)})";
    }
    if (type.element is EnumElement) {
      return "a.choice('$path', ${_type(type)}.values)";
    }
    if (type.element.library.uri.isScheme('dart')) {
      throw _Obstacle(
          'a type that cannot be made up (${type.element.name})', path);
    }
    if (depth >= 4) {
      throw _Obstacle('arguments nested too deeply', path);
    }
    return _instance(type, path, depth + 1, types);
  }

  /// Something to pass for a parameter that is a function of [type].
  String _function(
      FunctionType type, String path, int depth, TypeSystem types) {
    final returned = type.returnType;
    if (returned is InterfaceType && !_isRohd(returned, 'Logic')) {
      // The constructors that are functions of this type.
      final fits = <String, String>{};
      for (final candidate in _classes) {
        // Only a class of the kind returned is worth the cost of asking
        // whether its type fits.
        if (candidate.isAbstract ||
            fits.length == 3 ||
            (candidate != returned.element &&
                !candidate.allSupertypes
                    .any((type) => type.element == returned.element))) {
          continue;
        }
        final made = types.instantiateInterfaceToBounds(
            element: candidate, nullabilitySuffix: NullabilitySuffix.none);
        if (!types.isSubtypeOf(made, returned)) {
          continue;
        }
        for (final constructor in made.constructors) {
          if (constructor.isPublic &&
              !constructor.metadata.hasDeprecated &&
              types.isSubtypeOf(constructor.type, type)) {
            final named =
                constructor.name == 'new' ? '' : '.${constructor.name}';
            fits['${candidate.name}$named'] =
                '${_type(made)}.${constructor.name}';
            break;
          }
        }
      }
      if (fits.isNotEmpty) {
        return "a.pick('$path', {${[
          for (final fit in fits.entries) "'${fit.key}': ${fit.value}"
        ].join(', ')}})";
      }
    }
    // An operator, for a function from one or two signals to a signal.
    final parameters = type.formalParameters;
    if (_isRohd(returned, 'Logic') &&
        parameters.every((parameter) =>
            parameter.isRequiredPositional &&
            _isRohd(parameter.type, 'Logic'))) {
      if (parameters.length == 1) {
        return "a.pick('$path', {'same': (x) => x, 'not': (x) => ~x})";
      }
      if (parameters.length == 2) {
        return "a.pick('$path', {'and': (x, y) => x & y, "
            "'or': (x, y) => x | y, 'xor': (x, y) => x ^ y})";
      }
    }
    // A function that needs nothing: one that builds what it returns,
    // which is made up as an argument of that type would be.
    if (parameters.every((parameter) => parameter.isOptional) &&
        returned is! VoidType) {
      final named = [
        for (final parameter in parameters)
          if (parameter.isNamed) parameter.name
      ];
      final positional = [
        for (final parameter in parameters)
          if (parameter.isOptionalPositional) parameter.name
      ];
      final taken = [
        if (positional.isNotEmpty) '[${positional.join(', ')}]',
        if (named.isNotEmpty) '{${named.join(', ')}}'
      ].join(', ');
      return '($taken) => '
          "${_make(returned, path, "'${path.split('.').last}'", depth, types)}";
    }
    throw _Obstacle('a function is needed', path);
  }

  /// The generated file: a signature for each public class of module in
  /// the libraries read that can be instantiated. [what] says in a comment
  /// what they are the classes of.
  String write({required String what}) {
    final modules = [
      for (final candidate in _classes)
        if (!candidate.isAbstract &&
            _extendsRohd(candidate, 'Module') &&
            _constructor(candidate.thisType) != null)
          candidate
    ];
    final entries = <String>[];
    for (final module in modules) {
      final library = module.library;
      final named = "'${module.name}', '${_address(library)}'";
      try {
        final call = _instance(
            library.typeSystem.instantiateInterfaceToBounds(
                element: module, nullabilitySuffix: NullabilitySuffix.none),
            '',
            0,
            library.typeSystem);
        entries.add('ModuleSignature($named, (a) => $call)');
      } on _Obstacle catch (obstacle) {
        entries.add('ModuleSignature.notBuilt($named, '
            "obstacle: '${obstacle.obstacle}', path: '${obstacle.path}')");
      }
    }
    final name = output.split(Platform.pathSeparator).last;
    return '''
// Copyright (C) ${DateTime.now().year} Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// $name
// How to build each class of module in $what with made-up arguments.
//
// Generated by tool/exploration/generate_builders.dart from the
// constructors of those classes. Do not edit it: generate it again.

// ignore_for_file: type=lint
// ignore_for_file: deprecated_member_use
// ignore_for_file: deprecated_member_use_from_same_package
// ignore_for_file: invalid_use_of_visible_for_testing_member
// ignore_for_file: unused_import

import 'package:rohd/exploration.dart';
${[
      for (final entry in _imports.entries)
        "import '${entry.key}' as ${entry.value};"
    ].join('\n')}

/// The classes of module in $what, each with how to build one.
final List<ModuleSignature> $variable = [
  ${entries.join(',\n  ')},
];
''';
  }
}

/// Usage: `dart run tool/exploration/generate_builders.dart --out FILE
/// PATH ...`, with options before the paths.
///
/// Writes to `FILE` a signature for each class of module declared in the
/// Dart files at or under each `PATH`.
///
/// - `--name NAME`: the variable to hold them (default `signatures`).
/// - `--what TEXT`: what they are the classes of, for a comment.
/// - `--exclude TEXT`: leave out files whose path contains `TEXT`. May be
///   given more than once.
/// - `--no-format`: leave the file as written. Formatting a file for a
///   large package takes about a minute, and is for a file that is kept
///   with the sources.
///
/// Reading a package takes some tens of seconds, and compiling this
/// program as long again, so a caller that runs it often does well to
/// compile it once (`dart compile kernel`) and to run it only when the
/// sources have changed.
///
/// This file is kept the same in ROHD and in each package that explores
/// its own classes, such as ROHD-HCL, because a package cannot import a
/// tool of another and `analyzer` is a development dependency of each.
/// What it writes is for the `ModuleSignature` of the ROHD it is run
/// with, so take ROHD's copy when taking a new ROHD.
Future<void> main(List<String> arguments) async {
  String? out;
  var name = 'signatures';
  var what = 'this package';
  var format = true;
  final exclude = <String>[];
  final paths = <String>[];
  for (var index = 0; index < arguments.length; index++) {
    switch (arguments[index]) {
      case '--out':
        out = arguments[++index];
      case '--name':
        name = arguments[++index];
      case '--what':
        what = arguments[++index];
      case '--exclude':
        exclude.add(arguments[++index]);
      case '--no-format':
        format = false;
      default:
        paths.add(arguments[index]);
    }
  }
  if (out == null || paths.isEmpty) {
    stderr.writeln('Usage: generate_builders.dart --out FILE [--name NAME] '
        '[--what TEXT] [--exclude TEXT] [--no-format] PATH ...');
    exit(64);
  }

  final files = BuilderGenerator.sources(paths, exclude: exclude);
  final generator = BuilderGenerator(output: out, variable: name);
  final reading = Stopwatch()..start();
  await generator.read(files, roots: paths);
  stderr.writeln('Read ${files.length} files in '
      '${reading.elapsed.inSeconds} s.');
  File(out)
    ..createSync(recursive: true)
    ..writeAsStringSync(generator.write(what: what));
  if (format) {
    final formatted =
        Process.runSync(Platform.resolvedExecutable, ['format', out]);
    if (formatted.exitCode != 0) {
      stderr.writeln('${formatted.stdout}${formatted.stderr}');
      exit(1);
    }
  }
}
