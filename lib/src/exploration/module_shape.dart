// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// module_shape.dart
// The shape of the hardware a module generates: what remains when its
// numbers and its repetition are taken out.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:convert';

import 'package:crypto/crypto.dart';
import 'package:rohd/rohd.dart';

/// The shape of the hardware that a built [Module] generates, and the
/// numbers that were taken out of it to leave the shape.
///
/// The generated SystemVerilog of every definition under the module is cut
/// into statements, and those into the items of their lists and the terms
/// of their chains of operators. In each piece every number is replaced by
/// a mark, and so is every name that is not a word of the language. What
/// is left is a kind of statement, and the shape is the set of kinds that
/// occur: two modules of the same shape are made of the same kinds of
/// statement, and differ only in how many there are of each, in the
/// numbers within them, and in what things are called.
///
/// Those numbers are kept with each of the [kinds]: how many times it
/// occurs, and the least, the greatest and the sum of the values found at
/// each place a number stood. Two modules of the same shape have the same
/// kinds in the same order, so that a number can be followed from one
/// configuration of a generator to another, to see whether it is constant
/// or follows a law.
///
/// This is a way of telling that a generator is doing the same thing at two
/// configurations. It does not establish that two modules behave alike.
class ModuleShape {
  /// Identifies the set of kinds of statement: 64 hexadecimal digits.
  late final String fingerprint;

  /// The kinds of statement, in the order of their text.
  late final List<ShapeKind> kinds;

  /// The shape of [top], which must have been built.
  ModuleShape(Module top)
      : this.ofSystemVerilog(SynthBuilder(top, SystemVerilogSynthesizer())
            .getSynthFileContents()
            .map((file) => file.contents)
            .join('\n'));

  /// The shape of the SystemVerilog [text].
  ModuleShape.ofSystemVerilog(String text) {
    final found = <String, ShapeKind>{};
    final withoutComments = text.replaceAll(_comment, '');
    for (final statement in withoutComments.split(_statementEnd)) {
      for (final item in statement.split(_itemEnd)) {
        final values = <int>[];
        final kind = item
            .replaceAllMapped(_token, (match) => _mark(match, values))
            .replaceAll(_grouping, '')
            .replaceAll(_spaces, ' ')
            .trim();
        if (kind.isNotEmpty) {
          (found[kind] ??= ShapeKind._(kind))._add(values);
        }
      }
    }
    final names = found.keys.toList()..sort();
    kinds = List.unmodifiable([for (final name in names) found[name]!]);
    fingerprint = sha256.convert(utf8.encode(names.join('\n'))).toString();
  }

  static final _comment = RegExp(r'/\*[\s\S]*?\*/|//[^\n]*');
  static final _statementEnd = RegExp('[\n;]');

  /// A comma, or the place before an operator that may be chained.
  static final _itemEnd = RegExp(',|(?<![&|])(?=[&|^+?])');
  static final _grouping = RegExp('[(){}]');
  static final _spaces = RegExp(r'\s+');
  static final _digits = RegExp(r'\d');

  /// A constant with its width, a name, or a number by itself.
  static final _token = RegExp(r"(\d+)'s?([hbdo])([0-9a-fA-F_xzXZ?]+)"
      r'|[A-Za-z_$][A-Za-z0-9_$]*'
      r'|\d+');

  /// A value too great to follow as a number is recorded as this.
  static const _great = -1;

  /// What stands for the token [match] in a kind of statement, adding to
  /// [values] the numbers it held.
  static String _mark(Match match, List<int> values) {
    final width = match.group(1);
    if (width == null) {
      final token = match.group(0)!;
      if (token.startsWith(_digits)) {
        values.add(int.tryParse(token) ?? _great);
        return 'N';
      }
      return _words.contains(token) || token.startsWith(r'$') ? token : 'I';
    }

    values.add(int.parse(width));
    final digits = match.group(3)!.replaceAll('_', '');
    final radix = const {'h': 16, 'b': 2, 'd': 10, 'o': 8}[match.group(2)]!;
    final value = BigInt.tryParse(digits, radix: radix);
    if (value == null) {
      // Unknown bits.
      return 'Kx';
    }
    values
      ..add(value.bitLength)
      ..add(value.bitLength < 31 ? value.toInt() : _great);
    return 'K';
  }

  /// The words of SystemVerilog that ROHD writes, which are kept as they
  /// are. Every other name is one that a designer or ROHD chose.
  static const _words = {
    'module', 'endmodule', 'input', 'output', 'inout', 'logic', 'wire', //
    'var', 'reg', 'bit', 'int', 'integer', 'signed', 'unsigned', 'assign',
    'always', 'always_comb', 'always_ff', 'always_latch', 'initial',
    'posedge', 'negedge', 'or', 'begin', 'end', 'if', 'else', 'case',
    'casez', 'casex', 'endcase', 'default', 'unique', 'priority', 'for',
    'generate', 'endgenerate', 'genvar', 'function', 'endfunction',
    'return', 'typedef', 'enum', 'struct', 'union', 'packed', 'parameter',
    'localparam', 'tri', 'supply0', 'supply1',
  };
}

/// One kind of statement in a [ModuleShape], with the numbers that were
/// taken out of its occurrences.
class ShapeKind {
  /// The statement with a mark in place of each number (`N`), constant
  /// (`K`) and name (`I`).
  final String text;

  /// How many times it occurs.
  int get count => _count;
  int _count = 0;

  /// The least value at each place a number stood.
  List<int> get least => _least;
  List<int> _least = [];

  /// The greatest value at each place a number stood.
  List<int> get greatest => _greatest;
  List<int> _greatest = [];

  /// The sum over the occurrences of the values at each place.
  List<int> get sum => _sum;
  List<int> _sum = [];

  ShapeKind._(this.text);

  void _add(List<int> values) {
    if (_count++ == 0) {
      _least = [...values];
      _greatest = [...values];
      _sum = [...values];
      return;
    }
    for (var place = 0; place < values.length; place++) {
      if (values[place] < _least[place]) {
        _least[place] = values[place];
      }
      if (values[place] > _greatest[place]) {
        _greatest[place] = values[place];
      }
      _sum[place] += values[place];
    }
  }
}
