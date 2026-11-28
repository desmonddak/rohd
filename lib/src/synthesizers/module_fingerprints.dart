// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// module_fingerprints.dart
// Identifying the hardware that a built module generates.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:convert';

import 'package:crypto/crypto.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/synthesizers/systemverilog/systemverilog_synthesis_result.dart';

/// Fingerprints of the definitions in the hierarchy of a built [Module].
///
/// A fingerprint identifies generated hardware by its content, so that
/// something established about one module (a proof, a simulation that
/// passed) can be recognized as established about another that generates
/// the same hardware, in another run or under another parent.
///
/// A fingerprint is taken from the SystemVerilog that ROHD generates for a
/// definition, leaving out the name of the definition and the names given
/// to the definitions of its submodules, which depend on what else was
/// generated with it. Two modules with the same fingerprint therefore
/// generate the same hardware. Two modules that generate the same hardware
/// may still differ in fingerprint, for instance in the name of an internal
/// signal, and a fingerprint holds for one version of ROHD.
///
/// Only a module with a definition of its own has fingerprints: a gate
/// written inline in its parent is part of the parent's.
class ModuleFingerprints {
  /// The module whose hierarchy this describes.
  final Module top;

  final SynthBuilder _builder;

  /// What was synthesized for each definition, by the name it was given.
  final Map<String, SynthesisResult> _results;

  final Map<String, String> _closed = {};
  final Map<String, String> _open = {};
  final Map<String, String> _ports = {};

  /// Fingerprints for [top], which must have been built, and everything
  /// below it.
  ModuleFingerprints(Module top)
      : this._(top, SynthBuilder(top, SystemVerilogSynthesizer()));

  ModuleFingerprints._(this.top, this._builder)
      : _results = {
          for (final result in _builder.synthesisResults)
            result.instanceTypeName: result
        };

  /// The SHA-256 of [text], as 64 hexadecimal digits.
  static String _hash(String text) =>
      sha256.convert(utf8.encode(text)).toString();

  /// One module for each distinct definition in the hierarchy.
  List<Module> get definitions =>
      [for (final result in _results.values) result.module];

  /// The name given to the definition of [module], or null if it has none.
  String? _type(Module module) => _builder.instanceTypeOf(module);

  static String _describe(Logic port) => [
        port.name,
        port.width,
        if (port is LogicArray) ...[
          port.dimensions.join('x'),
          port.numUnpackedDimensions
        ],
      ].join(' ');

  String _portsText(SynthesisResult result) {
    if (result is SystemVerilogSynthesisResult) {
      return result.portsText;
    }
    final module = result.module;
    return [
      for (final port in module.inputs.values) 'input ${_describe(port)}',
      for (final port in module.outputs.values) 'output ${_describe(port)}',
      for (final port in module.inOuts.values) 'inout ${_describe(port)}',
    ].join('\n');
  }

  String _text(SynthesisResult result, String Function(Module module) typeOf) {
    if (result is SystemVerilogSynthesisResult) {
      return '${result.portsText}\n${result.contentsText(typeOf)}';
    }
    if (result is SystemVerilogCustomDefinitionSynthesisResult) {
      return (result.module as SystemVerilog).definitionVerilog('*')!;
    }
    throw StateError('Unexpected result of synthesis: ${result.runtimeType}');
  }

  /// The fingerprint of the ports of [module]: their names, directions and
  /// widths, and nothing of what is inside. Null if [module] has no
  /// definition of its own.
  String? ports(Module module) {
    final type = _type(module);
    return type == null
        ? null
        : _ports[type] ??= _hash('ports\n${_portsText(_results[type]!)}');
  }

  /// The fingerprint of [module] and everything below it. Null if [module]
  /// has no definition of its own.
  ///
  /// Whatever holds of the hardware of one module holds of any other with
  /// the same closed fingerprint.
  String? closed(Module module) {
    final type = _type(module);
    return type == null
        ? null
        : _closed[type] ??= _hash('closed\n'
            '${_text(_results[type]!, (child) => closed(child) ?? '*')}');
  }

  /// The fingerprint of [module] with each submodule that has a definition
  /// reduced to its ports. Null if [module] has no definition of its own.
  ///
  /// It is unchanged when a submodule is replaced by another with the same
  /// ports, so it identifies what was established about [module] from what
  /// its submodules promise, and not from what they contain.
  String? open(Module module) {
    final type = _type(module);
    return type == null
        ? null
        : _open[type] ??= _hash('open\n'
            '${_text(_results[type]!, (child) => ports(child) ?? '*')}');
  }
}
