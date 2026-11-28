// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// module_signature.dart
// Constructing a module from the signature of its constructor alone.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:mirrors';

import 'package:rohd/rohd.dart';

/// What a [Knob] sets.
enum KnobKind {
  /// An `int` or `BigInt` parameter.
  number,

  /// The width of a signal passed as an argument.
  width,

  /// The length of a list passed as an argument.
  length,

  /// A `bool` parameter, or whether an argument that may be left out is
  /// given.
  toggle,

  /// A parameter of an `enum` type.
  choice,
}

/// One thing that can be varied in constructing a module from its
/// signature: a parameter that is a number, a flag or a choice, the width
/// of a signal or the length of a list.
class Knob {
  /// Where in the signature it is: the names of the parameters leading to
  /// it, as in `ports[].dataWidth`, `a.width` or `carryIn?`.
  final String path;

  /// What it sets.
  final KnobKind kind;

  /// The value it has when nothing says otherwise: a default written in the
  /// signature, or null where the signature gives none.
  final Object? base;

  /// For a [KnobKind.choice], the values to choose from.
  final List<Object> choices;

  Knob._(this.path, this.kind, {this.base, this.choices = const []});

  @override
  String toString() => path;
}

/// Thrown when arguments cannot be made up for a constructor.
class NotSynthesizedException implements Exception {
  /// The kind of obstacle, the same for every constructor it stops.
  final String obstacle;

  /// The parameter at which it was met.
  final String path;

  /// A constructor stopped by [obstacle] at [path].
  NotSynthesizedException(this.obstacle, this.path);

  @override
  String toString() => '$obstacle at $path';
}

/// A class of [Module] as its constructor's signature describes it, from
/// which instances are constructed with made-up arguments.
///
/// Arguments are made up from the types of the parameters: a signal for a
/// [Logic], a number for an `int`, a list of made-up elements for a `List`,
/// and for any other class an instance constructed in the same way. What
/// can be varied in doing so is a [Knob]. The values come from a point,
/// which gives the value of each knob it names, and otherwise from the
/// default written in the signature or from the sizes given to
/// [construct].
///
/// Nothing is known here of what a constructor requires of its arguments.
/// A constructor that throws is telling its caller that.
///
/// This uses `dart:mirrors`, and so runs only in the Dart VM: in a test or
/// a program run with `dart run`, and not in one compiled ahead of time or
/// for the web.
class ModuleSignature {
  final ClassMirror _class;

  /// The knobs met in constructing instances so far, by path.
  final Map<String, Knob> knobs = {};

  ModuleSignature._(this._class);

  /// The signature of the class [type], which must extend [Module].
  factory ModuleSignature.of(Type type) {
    final mirror = reflectClass(type);
    if (!mirror.isSubclassOf(_module)) {
      throw ArgumentError.value(type, 'type', 'Not a class of Module.');
    }
    return ModuleSignature._(mirror);
  }

  /// The signatures of the public classes of [Module] that can be
  /// instantiated, in the libraries of the package named [package] that the
  /// running program has loaded, in order of name.
  ///
  /// A class appears once however many libraries export it. Give [include]
  /// to leave out libraries by their `package:` address.
  static List<ModuleSignature> inPackage(String package,
      {bool Function(Uri library)? include}) {
    final found = <String, ModuleSignature>{};
    for (final library in currentMirrorSystem().libraries.values) {
      if (library.uri.scheme != 'package' ||
          library.uri.pathSegments.first != package ||
          !(include?.call(library.uri) ?? true)) {
        continue;
      }
      for (final declaration in library.declarations.values) {
        if (declaration is ClassMirror &&
            !declaration.isPrivate &&
            !declaration.isAbstract &&
            declaration.isSubclassOf(_module) &&
            _constructor(declaration) != null) {
          found[MirrorSystem.getName(declaration.qualifiedName)] =
              ModuleSignature._(declaration);
        }
      }
    }
    return found.values.toList()..sort((a, b) => a.name.compareTo(b.name));
  }

  /// The name of the class.
  String get name => MirrorSystem.getName(_class.simpleName);

  /// The library that declares the class.
  Uri get library => (_class.owner! as LibraryMirror).uri;

  /// The type of the class.
  Type get type => _class.reflectedType;

  static final _module = reflectClass(Module);
  static final _logic = reflectClass(Logic);

  /// Names that a signal of one bit is given, whatever else is wide.
  static final _oneBit = RegExp(r'^(clk|clock|reset|rst|en|enable|valid|ready)$'
      r'|(Clk|Clock|Reset|Rst|Enable|Valid|Ready)$'
      '|^(clk|clock|reset|rst)[A-Z_]');

  /// The constructor to use: of those that are public, the unnamed one or
  /// else the first, leaving a deprecated one for when there is no other.
  static MethodMirror? _constructor(ClassMirror type) {
    final public = type.declarations.values
        .whereType<MethodMirror>()
        .where((method) => method.isConstructor && !method.isPrivate)
        .toList();
    final current = public
        .where((constructor) => !constructor.metadata
            .any((annotation) => annotation.reflectee is Deprecated))
        .toList();
    final constructors = current.isEmpty ? public : current;
    if (constructors.isEmpty) {
      return null;
    }
    return constructors.firstWhere(
        (constructor) =>
            MirrorSystem.getName(constructor.constructorName).isEmpty,
        orElse: () => constructors.first);
  }

  /// Constructs an instance at [point], which gives the value of each knob
  /// by its path: an `int` for a number, width or length, a `bool` for a
  /// toggle, and one of [Knob.choices] for a choice.
  ///
  /// A knob that [point] does not name has the default written in the
  /// signature. Where there is none, a number is [number], a signal is
  /// [width] bits wide, a list has [length] elements, a toggle is off and a
  /// choice is the first.
  ///
  /// Returns the instance with the value that every knob met had. Throws
  /// [NotSynthesizedException] if an argument cannot be made up, and
  /// whatever the constructor throws if it does not accept what was.
  ({Module module, Map<String, Object> point}) construct(
      Map<String, Object> point,
      {int number = 4,
      int width = 8,
      int length = 2}) {
    final making = _Making(this, point, number, width, length);
    final module = making.instance(_class, '', 0, const {})! as Module;
    return (module: module, point: making.used);
  }
}

/// Making up the arguments of one construction.
class _Making {
  final ModuleSignature signature;
  final Map<String, Object> point;
  final int number;
  final int width;
  final int length;

  /// The value each knob met had.
  final Map<String, Object> used = {};

  _Making(this.signature, this.point, this.number, this.width, this.length);

  /// The value of the knob at [path], which is noted as met.
  T _value<T extends Object>(String path, KnobKind kind, T otherwise,
      {Object? base, List<Object> choices = const []}) {
    signature.knobs[path] ??= Knob._(path, kind, base: base, choices: choices);
    final given = point[path];
    return used[path] = given is T ? given : otherwise;
  }

  /// The parameters of every [Module] that say what it is called.
  static const _naming = {
    'name',
    'definitionName',
    'reserveName',
    'reserveDefinitionName'
  };

  /// Whether each named parameter of [constructor] is written as required,
  /// by name, as far as its source says.
  static Map<String, bool> _required(MethodMirror constructor) {
    final required = <String, bool>{};
    final source =
        constructor.source?.replaceAll(RegExp(r'/\*[\s\S]*?\*/|//[^\n]*'), '');
    if (source == null) {
      return required;
    }
    // The parameters are between the first parenthesis after the name of
    // the class, which annotations may come before, and its partner.
    final className = MirrorSystem.getName(constructor.owner!.simpleName);
    final start = source.indexOf(
        '(',
        RegExp('(^|\\s)${RegExp.escape(className)}\\b[\\w.\\s]*\\(')
                .firstMatch(source)
                ?.start ??
            0);
    var depth = 0;
    var piece = StringBuffer();
    void finish() {
      final text = piece.toString().split('=').first.trim();
      final name = RegExp(r'([A-Za-z_$][\w$]*)\s*$').firstMatch(text);
      if (name != null) {
        required[name.group(1)!] = RegExp(r'\brequired\b').hasMatch(text);
      }
      piece = StringBuffer();
    }

    for (var index = start + 1; index < source.length; index++) {
      final character = source[index];
      if ('(<'.contains(character)) {
        depth++;
      } else if (character == '>' && source[index - 1] != '=') {
        depth--;
      } else if (character == ')') {
        if (depth-- == 0) {
          finish();
          break;
        }
      }
      if (depth == 0 && character == ',') {
        finish();
      } else if (depth > 0 || !'{}[]'.contains(character)) {
        piece.write(character);
      }
    }
    return required;
  }

  /// Whether [type] says what each of its type parameters is.
  static bool _closed(TypeMirror type) =>
      type is ClassMirror && type.typeArguments.every(_closed);

  /// A new instance of [type], reached in the signature by [path], at
  /// [depth] classes below the module. [given] is what the type parameters
  /// of the class whose constructor asks for it are, by name.
  Object? instance(
      ClassMirror type, String path, int depth, Map<String, TypeMirror> given) {
    final declaration = type.originalDeclaration as ClassMirror;
    final name = MirrorSystem.getName(declaration.simpleName);
    // With its type parameters all said, an instance has them. Otherwise
    // each is what it is bounded by, here and in what is made for it.
    final closed = type != declaration && _closed(type);
    final parameters = {
      if (closed)
        for (final (index, variable) in declaration.typeVariables.indexed)
          MirrorSystem.getName(variable.simpleName): type.typeArguments[index]
    };
    if (declaration.isAbstract) {
      throw NotSynthesizedException('an abstract class ($name)', path);
    }
    final constructor = ModuleSignature._constructor(declaration);
    if (constructor == null) {
      throw NotSynthesizedException('no public constructor ($name)', path);
    }
    final required = _required(constructor);
    final positional = <Object?>[];
    final named = <Symbol, Object?>{};
    for (final parameter in constructor.parameters) {
      final parameterName = MirrorSystem.getName(parameter.simpleName);
      final at = path.isEmpty ? parameterName : '$path.$parameterName';
      if (!parameter.isOptional || (required[parameterName] ?? false)) {
        final value =
            make(parameter.type, at, parameterName, depth, parameters);
        if (parameter.isNamed) {
          named[parameter.simpleName] = value;
        } else {
          positional.add(value);
        }
        continue;
      }
      if (!parameter.isNamed || _naming.contains(parameterName)) {
        // The optional positional parameters after one left out must be
        // left out too, so all are. What a module is called changes
        // nothing that it is.
        continue;
      }
      final value = _optional(parameter, at, parameterName, depth, parameters);
      if (value != null) {
        named[parameter.simpleName] = value;
      }
    }
    return (closed ? type : declaration)
        .newInstance(constructor.constructorName, positional, named)
        .reflectee;
  }

  /// The argument for a named parameter that may be left out, or null to
  /// leave it out.
  Object? _optional(ParameterMirror parameter, String path, String name,
      int depth, Map<String, TypeMirror> given) {
    final type = parameter.type;
    if (type is! ClassMirror) {
      return null;
    }
    final typeName = MirrorSystem.getName(type.simpleName);
    if (parameter.hasDefaultValue) {
      final written = parameter.defaultValue?.reflectee as Object?;
      if (written is bool) {
        return _value(path, KnobKind.toggle, written, base: written);
      }
      if (written is int) {
        return _value(path, KnobKind.number, written, base: written);
      }
      if (written != null && type.isEnum) {
        return _value(path, KnobKind.choice, written,
            base: written, choices: _choices(type));
      }
      return null;
    }
    // Without a default it may be null: a signal or a number that the
    // module does without unless it is given.
    final signal = type.isSubclassOf(ModuleSignature._logic);
    if (!signal && typeName != 'int') {
      return null;
    }
    if (ModuleSignature._oneBit.hasMatch(name) &&
        RegExp('^(clk|clock|reset|rst)', caseSensitive: false).hasMatch(name)) {
      // A clock or reset is given if it can be.
      return make(type, path, name, depth, given);
    }
    return _value('$path?', KnobKind.toggle, false, base: false)
        ? make(type, path, name, depth, given)
        : null;
  }

  static List<Object> _choices(ClassMirror type) =>
      (type.getField(#values).reflectee as List).cast<Object>();

  /// A made-up value of [type] for the parameter called [name], reached in
  /// the signature by [path]. [given] is what the type parameters of the
  /// class that asks for it are, by name.
  Object? make(TypeMirror type, String path, String name, int depth,
      Map<String, TypeMirror> given) {
    if (type is FunctionTypeMirror || type is TypedefMirror) {
      throw NotSynthesizedException('a function is needed', path);
    }
    if (type is TypeVariableMirror) {
      return make(
          given[MirrorSystem.getName(type.simpleName)] ?? type.upperBound,
          path,
          name,
          depth,
          given);
    }
    if (type is! ClassMirror) {
      throw NotSynthesizedException(
          'a type that cannot be made up '
          '(${MirrorSystem.getName(type.simpleName)})',
          path);
    }
    final typeName = MirrorSystem.getName(type.simpleName);
    switch (typeName) {
      case 'int':
        return _value(path, KnobKind.number, number);
      case 'bool':
        return _value(path, KnobKind.toggle, false);
      case 'String':
        return name;
      case 'dynamic' || 'Object':
        return _signal(path, name);
      case 'List' || 'Iterable':
        var element = type.typeArguments.isEmpty
            ? ModuleSignature._logic
            : type.typeArguments.first;
        while (element is TypeVariableMirror) {
          element = given[MirrorSystem.getName(element.simpleName)] ??
              element.upperBound;
        }
        final count = _value('$path.length', KnobKind.length, length);
        final items = [
          for (var index = 0; index < count; index++)
            make(element, '$path[]', '$name$index', depth, given)
        ];
        // A list of the element type exactly, as the parameter requires:
        // the type of what was made, or what the signature says if nothing
        // was.
        final of = items.isNotEmpty
            ? items.first.runtimeType
            : _closed(element)
                ? element.reflectedType
                : Object;
        final list = (reflectType(List, [of]) as ClassMirror).newInstance(
            #empty, const [], const {#growable: true}).reflectee as List;
        items.forEach(list.add);
        return list;
      case 'BigInt':
        return BigInt.from(_value(path, KnobKind.number, number));
      case 'double' || 'num' || 'Map' || 'Set' || 'Type':
        throw NotSynthesizedException(
            'a type that cannot be made up ($typeName)', path);
    }
    if (type.isEnum) {
      final choices = _choices(type);
      return _value(path, KnobKind.choice, choices.first, choices: choices);
    }
    if (type.originalDeclaration == ModuleSignature._logic) {
      return _signal(path, name);
    }
    if (depth >= 4) {
      throw NotSynthesizedException('arguments nested too deeply', path);
    }
    return instance(type, path, depth + 1, given);
  }

  Logic _signal(String path, String name) => Logic(
      name: name,
      width: ModuleSignature._oneBit.hasMatch(name)
          ? 1
          : _value('$path.width', KnobKind.width, width));
}
