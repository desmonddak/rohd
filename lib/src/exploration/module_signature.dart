// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// module_signature.dart
// A class of module as its constructor's signature describes it: what can
// be varied in building one, and how one is built.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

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

  /// A parameter of an `enum` type, or one of several things that would do
  /// for a parameter, such as the implementations that fit a function.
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
/// A signature is not written by hand. `tool/exploration/
/// generate_builders.dart` reads the source of a package and writes one for
/// each of its classes of module: a function that calls the constructor,
/// taking each argument from an [Arguments] by the type of its parameter.
/// A signal is made for a [Logic], a number for an `int`, a list of made-up
/// elements for a `List`, and for any other class an instance constructed
/// in the same way. What can be varied in doing so is a [Knob].
///
/// Nothing is known here of what a constructor requires of its arguments.
/// A constructor that throws is telling its caller that.
class ModuleSignature {
  /// The name of the class.
  final String name;

  /// The library that declares the class.
  final String library;

  final Module Function(Arguments arguments)? _build;
  final NotSynthesizedException? _obstacle;

  /// The knobs met in constructing instances so far, by path.
  final Map<String, Knob> knobs = {};

  /// The class [name] of [library], an instance of which [build] makes
  /// with the arguments it takes from what it is given.
  ModuleSignature(
      this.name, this.library, Module Function(Arguments arguments) build)
      : _build = build,
        _obstacle = null;

  /// The class [name] of [library], for whose constructor arguments cannot
  /// be made up because of [obstacle] at the parameter [path].
  ModuleSignature.notBuilt(this.name, this.library,
      {required String obstacle, required String path})
      : _build = null,
        _obstacle = NotSynthesizedException(obstacle, path);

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
          int length = 2}) =>
      _construct(point, number, width, length, recorded: false);

  /// Reconstructs a point recorded by exploration of this exact builder.
  ///
  /// In a recorded point enum choices are encoded as a one-element list
  /// containing their index in the choices supplied by the builder. A
  /// recorded point must supply every knob the builder uses.
  Module reconstruct(Map<String, Object> point,
      {required int number, required int width, required int length}) {
    final made = _construct(point, number, width, length, recorded: true);
    if (made.point.length != point.length) {
      throw StateError('Recorded $name point contains unused arguments.');
    }
    return made.module;
  }

  ({Module module, Map<String, Object> point}) _construct(
      Map<String, Object> point, int number, int width, int length,
      {required bool recorded}) {
    if (_build == null) {
      throw _obstacle!;
    }
    final arguments = Arguments._(this, point, number, width, length, recorded);
    return (module: _build(arguments), point: arguments._used);
  }
}

/// Where the arguments of one construction of a module come from: each is
/// asked for by what its parameter is, and by where the parameter is in the
/// signature.
///
/// This is what the function of a [ModuleSignature] is written against.
class Arguments {
  final ModuleSignature _signature;
  final Map<String, Object> _point;
  final int _number;
  final int _width;
  final int _length;
  final bool _recorded;

  /// The value each knob met had.
  final Map<String, Object> _used = {};

  Arguments._(this._signature, this._point, this._number, this._width,
      this._length, this._recorded);

  /// Names that a signal of one bit is given, whatever else is wide.
  static final _oneBit = RegExp(r'^(clk|clock|reset|rst|en|enable|valid|ready)$'
      r'|(Clk|Clock|Reset|Rst|Enable|Valid|Ready)$'
      '|^(clk|clock|reset|rst)[A-Z_]');

  /// The value of the knob at [path], which is noted as met.
  T _value<T extends Object>(String path, KnobKind kind, T otherwise,
      {Object? base, List<Object> choices = const []}) {
    _signature.knobs[path] ??= Knob._(path, kind, base: base, choices: choices);
    var given = _point[path];
    if (_recorded) {
      if (given case [final int index]
          when index >= 0 && index < choices.length) {
        given = choices[index];
      }
      if (given is! T ||
          (kind == KnobKind.choice && !choices.contains(given))) {
        throw StateError(
            'Recorded ${_signature.name} point has no valid value for $path.');
      }
    }
    return _used[path] = given is T ? given : otherwise;
  }

  /// The number for the `int` parameter at [path], whose default is [base]
  /// if the signature gives one.
  int number(String path, {int? base}) =>
      _value(path, KnobKind.number, base ?? _number, base: base);

  /// The number for the `BigInt` parameter at [path].
  BigInt big(String path) => BigInt.from(number(path));

  /// The flag for the `bool` parameter at [path], whose default is [base].
  bool toggle(String path, {bool base = false}) =>
      _value(path, KnobKind.toggle, base, base: base);

  /// Whether the argument at [path], which may be left out, is given. The
  /// knob is named for the parameter with a question mark after it.
  bool given(String path) => _value('$path?', KnobKind.toggle, false);

  /// One of [choices] for the parameter at [path], whose default is [base]
  /// if the signature gives one, and otherwise the first.
  T choice<T extends Object>(String path, List<T> choices, {T? base}) =>
      _value<Object>(path, KnobKind.choice, base ?? choices.first,
          base: base, choices: choices) as T;

  /// One of several things that would do for the parameter at [path], each
  /// under a name that says what it is: the first, unless the point names
  /// another.
  T pick<T>(String path, Map<String, T> named) =>
      named[_value(path, KnobKind.choice, named.keys.first,
          choices: named.keys.toList())] as T;

  /// A signal for the [Logic] parameter at [path], called [name]. One named
  /// as a clock, reset, enable, valid or ready is one bit wide, and any
  /// other has a width that is a knob.
  Logic signal(String path, String name) => Logic(
      name: name,
      width: _oneBit.hasMatch(name)
          ? 1
          : _value('$path.width', KnobKind.width, _width));

  /// A list for the parameter at [path], with each element made by
  /// [element] from its index. The length is a knob, and the knobs of the
  /// elements are shared by all of them.
  List<T> list<T>(String path, T Function(int index) element) => [
        for (var index = 0,
                count = _value('$path.length', KnobKind.length, _length);
            index < count;
            index++)
          element(index)
      ];
}
