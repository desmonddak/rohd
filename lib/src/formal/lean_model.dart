// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_model.dart
// The Lean 4 definitions of a top-level module, with proof and
// co-simulation scaffolding.
//
// This file performs no file I/O; callers write the returned sources.
//
// 2026 November 24
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:math';

import 'package:rohd/rohd.dart';

/// A Lean source file: its path relative to the Lean project root, the Lean
/// module name it defines, and its contents.
typedef LeanFile = ({String path, String module, String contents});

/// The values on a module's ports at one moment, keyed by port name.
typedef LeanVector = ({
  Map<String, LogicValue> inputs,
  Map<String, LogicValue> outputs
});

/// A model and the Lean text (theorems and `#guard` checks) to check
/// against it, with the modules that text needs imported and the namespaces
/// it needs opened. The text may also refer to the models in `others`.
typedef LeanSection = ({
  LeanModel model,
  List<LeanModel> others,
  String body,
  List<String> imports,
  List<String> opens
});

/// A submodule that a model replaces by what its contract says it behaves
/// as: the submodule, its contract, the name of the definition put in its
/// place, and the model of the module the contract gives to behave as, if
/// it gives one.
typedef LeanOpening = ({
  Module module,
  LeanContract contract,
  String name,
  LeanModel? reference,
});

/// One resolved Lean definition belonging to a [LeanModel].
class LeanDefinition {
  final LeanSynthesisResult? _result;

  /// The synthesis result this definition was produced from. A definition
  /// written from the terms of a contract has none.
  LeanSynthesisResult get result =>
      _result ?? (throw StateError('$name was written from a contract.'));

  /// The final Lean name of the definition (e.g. `FullAdder_W1_3f9a2c1d7b04`).
  final String name;

  /// The resolved Lean source text.
  final String source;

  /// Final names of the child definitions referenced by [source].
  final List<String> children;

  /// A hash of the definition's contents, independent of its own name.
  ///
  /// Two definitions with equal hashes are the same Lean term up to naming,
  /// so every theorem about one holds of the other.
  final String contentHash;

  final String _modulePrefix;

  LeanDefinition._(LeanSynthesisResult result, this.name, this.source,
      this.children, this.contentHash)
      : _result = result,
        isSequential = result.isSequential,
        widthParameters = result.widthParameters,
        _modulePrefix = result.synthesizer.generatedModulePrefix;

  /// A definition without state that was written and not synthesized.
  LeanDefinition._written(
      this.name, this.source, this.contentHash, this._modulePrefix,
      {this.widthParameters = const []})
      : _result = null,
        children = const [],
        isSequential = false;

  /// Whether this definition is a transition system.
  final bool isSequential;

  /// Names of the implicit symbolic-width parameters of this definition.
  final List<String> widthParameters;

  /// The Lean module name of the generated file (for `import`).
  String get moduleName => '$_modulePrefix.$name';

  static const _namespaceLine = '\nnamespace ';

  /// The declarations of [source] in their namespace, without the imports
  /// and options that begin a file.
  String get declarations =>
      source.substring(source.indexOf(_namespaceLine) + 1);

  /// The declarations alone, to be placed in a namespace of the caller's
  /// choosing within the generated one.
  String get inner {
    final text = declarations;
    return text.substring(
        text.indexOf('\n') + 1, text.lastIndexOf('\nend ') + 1);
  }

  /// The hand-written modules that [source] imports.
  List<String> get libraryImports => [
        for (final line
            in source.substring(0, source.indexOf(_namespaceLine)).split('\n'))
          if (line.startsWith('import ') &&
              !line.startsWith('import $_modulePrefix.'))
            line.substring('import '.length)
      ];
}

/// The complete set of generated Lean definitions for a built top [Module].
///
/// Non-top definitions receive content-addressed names
/// (`<definitionName>_<hash>`) so that identical sub-components generated
/// under different tops share one Lean definition and any lemma proved about
/// it, while differently-parameterized components with the same ROHD
/// definition name never collide. The top definition keeps its ROHD
/// definition name; callers must keep top names unique within a generated
/// directory.
class LeanModel {
  /// The top-level module that was modeled.
  final Module top;

  /// The synthesizer (and options) used to generate the model.
  final LeanSynthesizer synthesizer;

  /// All definitions, bottom-up (children before parents).
  late final List<LeanDefinition> definitions;

  final List<({List<LogicValue> inputs, List<LogicValue> outputs})> _vectors =
      [];

  final List<
      ({
        Object state,
        List<LogicValue> inputs,
        List<LogicValue> outputs,
        Object? next
      })> _transitions = [];

  int _skippedTransitions = 0;

  /// The model of the hardware itself that this one abstracts, if this was
  /// made by [abstracted].
  final LeanModel? abstracts;

  /// The submodules replaced by their contracts. These are direct children
  /// of [top] unless recursive abstraction was requested.
  final List<LeanOpening> opened;

  /// The name given to each definition, by its name at synthesis.
  final Map<String, String> _finalNames;

  /// Both versions of each intermediate definition rebuilt in a recursive
  /// abstraction. The link opens their wiring, not the contracted leaves.
  final Set<String> _nestedUnfold;
  final _contractResults = Expando<LeanSynthesisResult>('contractSignatures');

  /// Generates the Lean model for [top], which must already be built, using
  /// [synthesizer] (defaulting to a [LeanSynthesizer] with default options).
  ///
  /// The top definition is named [name], defaulting to its ROHD definition
  /// name.
  LeanModel(Module top, {LeanSynthesizer? synthesizer, String? name})
      : this._(top, synthesizer ?? LeanSynthesizer(), name);

  /// With [opened], each submodule there is replaced by the definition
  /// named for it, which is among [standing]. With [asChild], the top is
  /// named by its content as the definitions beneath it are.
  LeanModel._(this.top, this.synthesizer, String? name,
      {this.abstracts,
      List<LeanOpening> opened = const [],
      List<LeanDefinition> standing = const [],
      bool asChild = false})
      : opened = List.unmodifiable(opened),
        _finalNames = {},
        _nestedUnfold = const {} {
    final standIns = <Module, LeanStandIn>{
      for (final opening in opened)
        opening.module: (name: opening.name, reference: opening.reference?.top)
    };
    final builder = SynthBuilder(top, synthesizer);
    final finalNames = _finalNames;
    final defs = <LeanDefinition>[...standing];
    for (final synthesized
        in builder.synthesisResults.cast<LeanSynthesisResult>()) {
      final isTop = identical(synthesized.module, top);
      final result = isTop && standIns.isNotEmpty
          ? synthesized.abstracted(standIns)
          : synthesized;
      final synthName = result.instanceTypeName;
      final hash = _contentHash(
          result.resolve(LeanSynthesisResult.selfToken, finalNames));
      final suffix = synthesizer.definitionSuffix;
      // By the name the module gives its definition, and not the one it is
      // given beside others of that name in this design, so that a
      // definition is called the same under every top.
      final own =
          LeanSynthesizer.sanitizeIdentifier(result.module.definitionName);
      final finalName = isTop && !asChild
          ? LeanSynthesizer.sanitizeIdentifier('${name ?? synthName}$suffix')
          : '$own${suffix}_$hash';
      finalNames[synthName] = finalName;
      defs.add(LeanDefinition._(
        result,
        finalName,
        result.resolve(finalName, finalNames),
        [
          for (final c in result.childSynthNames) finalNames[c]!,
          if (isTop)
            for (final submodule in result.instanceNames.keys)
              if (standIns[submodule] case final standIn?) standIn.name,
        ],
        hash,
      ));
    }
    // A submodule none of whose outputs is used is not referenced by its
    // parent, so its definition is not imported and cannot be unfolded.
    final byName = {for (final d in defs) d.name: d};
    final reachable = <String>{};
    final pending = [defs.firstWhere((d) => identical(d._result?.module, top))];
    while (pending.isNotEmpty) {
      final definition = pending.removeLast();
      if (reachable.add(definition.name)) {
        pending.addAll(definition.children.map((c) => byName[c]!));
      }
    }
    // What stands in for a submodule may be the definition of another.
    final listed = <String>{};
    definitions = List.unmodifiable(
        defs.where((d) => reachable.contains(d.name) && listed.add(d.name)));
  }

  LeanModel._fromNested(LeanModel hardware, this.synthesizer,
      List<LeanOpening> cuts, Set<String> unfold, List<LeanDefinition> resolved)
      : top = hardware.top,
        abstracts = hardware,
        opened = List.unmodifiable(cuts),
        _finalNames = hardware._finalNames,
        _nestedUnfold = Set.unmodifiable(unfold) {
    definitions = List.unmodifiable(resolved);
  }

  static int _mul32(int a, int b) =>
      ((a & 0xffff) * b + ((((a >>> 16) * b) & 0xffff) << 16)) & 0xffffffff;

  /// A 48-bit FNV-1a based hash of [text] as 12 hexadecimal digits, computed
  /// with 32-bit arithmetic so that it is identical on every platform.
  static String _contentHash(String text) {
    const prime = 0x01000193;
    var h1 = 0x811c9dc5;
    var h2 = 0x9747b28c;
    final units = text.codeUnits;
    for (var i = 0; i < units.length; i++) {
      final unit = units[i];
      h1 = _mul32(h1 ^ (unit & 0xff), prime);
      h1 = _mul32(h1 ^ (unit >>> 8), prime);
      h2 = _mul32(h2 ^ ((unit + i) & 0xff), prime);
      h2 = _mul32(h2 ^ ((unit >>> 8) ^ ((i >>> 8) & 0xff)), prime);
    }
    return h1.toRadixString(16).padLeft(8, '0') +
        (h2 & 0xffff).toRadixString(16).padLeft(4, '0');
  }

  /// A model of [top] in which each submodule that one of [contracts]
  /// applies to is replaced by what the contract says it behaves as,
  /// named [name].
  ///
  /// By default only direct children are considered. With [recursive],
  /// descend through the generated combinational definitions until a
  /// contract matches. Shared definitions are visited once. The search
  /// does not descend through stateful children. Pass all contracts together
  /// on the hardware model rather than on a previous abstraction.
  ///
  /// What is proved of it is proved once for every choice of those
  /// submodules. It holds of this model, the hardware itself, given
  /// [linkCheck] and that each submodule here meets its contract, which
  /// [contractObligations] are the checks of.
  ///
  /// Where there is state, what holds of the hardware is what was proved
  /// with each state replaced by the one that corresponds to it: the
  /// outputs in a cycle are the same from corresponding states, and the
  /// next states correspond.
  Future<LeanModel> abstracted(List<LeanContract> contracts,
      {String? name, bool recursive = false}) async {
    if (recursive && abstracts != null) {
      throw LeanSynthesisException('Apply recursive contracts to the hardware '
          'model, not to an existing abstraction ($topName).');
    }
    // What a synthesizer has learned of a module is of the module as it
    // was modeled, and this models the top again with other things in it.
    final own = synthesizer.copy();
    final opened = <LeanOpening>[];
    final standing = <String, LeanDefinition>{};
    Future<LeanOpening> open(Module submodule, LeanContract contract) async {
      final build = contract.reference;
      if (build == null) {
        if (LeanSynthesizer.isSequential(submodule)) {
          throw LeanSynthesisException(
              'The contract ${contract.name} says what the outputs of '
              '${submodule.definitionName} are of its inputs, and it has '
              'state: give it a module to behave as.');
        }
        final written = _written(submodule, contract, own);
        standing.putIfAbsent(written.name, () => written);
        return (
          module: submodule,
          contract: contract,
          name: written.name,
          reference: null
        );
      }
      final reference = build(submodule);
      String ports(Map<String, Logic> of) =>
          (of.entries.map((port) => '${port.key}[${port.value.width}]').toList()
                ..sort())
              .join(' ');
      if (ports(reference.inputs) != ports(submodule.inputs) ||
          ports(reference.outputs) != ports(submodule.outputs)) {
        throw LeanSynthesisException('What the contract ${contract.name} gives '
            '${submodule.definitionName} to behave as has other ports: '
            '${ports(reference.inputs)} to '
            '${ports(reference.outputs)}, and not '
            '${ports(submodule.inputs)} to ${ports(submodule.outputs)}.');
      }
      if (!reference.hasBuilt) {
        await reference.build();
      }
      if (LeanSynthesizer.isSequential(reference) !=
          LeanSynthesizer.isSequential(submodule)) {
        throw LeanSynthesisException(
            'Of ${submodule.definitionName} and what the contract '
            '${contract.name} gives it to behave as, one has state and the '
            'other has none.');
      }
      final model = LeanModel._(reference, own, null, asChild: true);
      final implementation = _contractResult(submodule);
      final replacement = model.topDefinition.result;
      if (implementation.widthParameters.join(' ') !=
              replacement.widthParameters.join(' ') ||
          implementation.hasExplicitParameters !=
              replacement.hasExplicitParameters ||
          implementation.requiresValidity != replacement.requiresValidity ||
          [...submodule.inputs.keys, ...submodule.outputs.keys].any((port) =>
              implementation.widthExpressionOf(port) !=
              replacement.widthExpressionOf(port))) {
        throw LeanSynthesisException(
            'The contract ${contract.name} must preserve the symbolic '
            'parameter names, port expressions and validity-evidence '
            'interface of ${submodule.definitionName}.');
      }
      // The parent is written by which outputs depend on which inputs
      // within a cycle, so a module and what it behaves as must agree.
      String shape(LeanSynthesizer by, Module of) => [
            (by.mooreOutputs(of).toList()..sort()).join(' '),
            for (final output
                in by.outputSupport(of).entries.toList()
                  ..sort((a, b) => a.key.compareTo(b.key)))
              '${output.key} from ${(output.value.toList()..sort()).join(' ')}'
          ].join('; ');
      if (LeanSynthesizer.isSequential(reference) &&
          shape(own, reference) != shape(synthesizer, submodule)) {
        throw LeanSynthesisException(
            'The outputs of ${submodule.definitionName} do not depend on '
            'its inputs within a cycle as those of what the contract '
            '${contract.name} gives it to behave as do: '
            '${shape(synthesizer, submodule)}, and not '
            '${shape(own, reference)}.');
      }
      for (final definition in model.definitions) {
        standing.putIfAbsent(definition.name, () => definition);
      }
      return (
        module: submodule,
        contract: contract,
        name: model.topName,
        reference: model
      );
    }

    final title = name ?? '${topName}_FromContracts';
    if (!recursive) {
      for (final submodule in top.subModules) {
        if (!own.generatesDefinition(submodule)) {
          continue;
        }
        final contract =
            contracts.where((c) => c.appliesTo(submodule)).firstOrNull;
        if (contract != null) {
          opened.add(await open(submodule, contract));
        }
      }
      return LeanModel._(top, own, title,
          abstracts: this, opened: opened, standing: standing.values.toList());
    }

    final original = {for (final d in definitions) d.name: d};
    final rewritten = <String, LeanDefinition>{};
    final unfold = <String>{};

    Future<LeanDefinition> visit(LeanDefinition before,
        {bool root = false}) async {
      final known = rewritten[before.name];
      if (known != null) {
        return known;
      }
      final standIns = <Module, LeanStandIn>{};
      for (final submodule in before.result.instanceNames.keys) {
        final contract =
            contracts.where((c) => c.appliesTo(submodule)).firstOrNull;
        if (contract != null) {
          final cut = await open(submodule, contract);
          opened.add(cut);
          standIns[submodule] = (name: cut.name, reference: cut.reference?.top);
        } else if (!LeanSynthesizer.isSequential(submodule)) {
          final child = original[definitionNameOf(submodule)]!;
          final after = await visit(child);
          if (!identical(child, after)) {
            standIns[submodule] = (name: after.name, reference: null);
          }
        }
      }
      if (standIns.isEmpty && !root) {
        return rewritten[before.name] = before;
      }

      final result = LeanSynthesisResult(
          before.result.module, before.result.synthNameOf, own,
          standIns: standIns);
      final hash = _contentHash(
          result.resolve(LeanSynthesisResult.selfToken, _finalNames));
      final name = root
          ? LeanSynthesizer.sanitizeIdentifier(title)
          : 'FromContracts_$hash';
      // Unchanged edges keep their hardware definitions, even if a different
      // occurrence of that definition was opened elsewhere.
      final after = LeanDefinition._(
          result,
          name,
          result.resolve(name, _finalNames),
          [
            for (final c in result.childSynthNames) _finalNames[c]!,
            for (final submodule in result.instanceNames.keys)
              if (standIns[submodule] case final standIn?) standIn.name,
          ],
          hash);
      if (!root) {
        unfold.addAll([before.name, after.name]);
        standing[after.name] = after;
      }
      return rewritten[before.name] = after;
    }

    final root = await visit(topDefinition, root: true);
    final available = {...original, ...standing, root.name: root};
    final listed = <String>{};
    final resolved = <LeanDefinition>[];
    void list(LeanDefinition definition) {
      if (listed.add(definition.name)) {
        for (final child in definition.children) {
          list(available[child]!);
        }
        resolved.add(definition);
      }
    }

    list(root);
    return LeanModel._fromNested(this, own, opened, unfold, resolved);
  }

  /// The definition that is what the terms of [contract] say [submodule]
  /// is, named by its content.
  LeanDefinition _written(
      Module submodule, LeanContract contract, LeanSynthesizer synthesizer) {
    final terms = contract.outputs!(submodule);
    final missing =
        submodule.outputs.keys.where((port) => !terms.containsKey(port));
    if (missing.isNotEmpty) {
      throw LeanSynthesisException(
          'The contract ${contract.name} does not say what '
          '${missing.join(', ')} of ${submodule.definitionName} is.');
    }
    const self = LeanSynthesisResult.selfToken;
    final result = _contractResult(submodule);
    final parameters = result.widthParameters;
    final structParams =
        parameters.isEmpty ? '' : ' (${parameters.join(' ')} : Nat)';
    final typeArgs = parameters.isEmpty ? '' : ' ${parameters.join(' ')}';
    final body = StringBuffer();
    if (result.hasExplicitParameters) {
      body
        ..writeln('def $self.Valid$structParams : Prop :=')
        ..writeln('  ${result.validityExpression}')
        ..writeln();
    }
    body.writeln('structure $self.Out$structParams where');
    for (final output in submodule.outputs.entries) {
      body.writeln('  ${LeanSynthesizer.sanitizeIdentifier(output.key)} : '
          '$_contractSignalType ${result.widthExpressionOf(output.key)}');
    }
    body.writeln();
    if (contract.opens.isNotEmpty) {
      body.writeln('open ${contract.opens.join(' ')} in');
    }
    body
      ..writeln('def $self${_parameterBinders(submodule)}'
          '${_validityBinder(submodule, self, requiredOnly: true)}'
          '${_binders(submodule)} : ($self.Out$typeArgs) :=')
      ..writeln('  { ${[
        for (final port in submodule.outputs.keys)
          '${LeanSynthesizer.sanitizeIdentifier(port)} := ${terms[port]}'
      ].join(', ')} }');
    final hash = _contentHash('$body');
    final name =
        '${LeanSynthesizer.sanitizeIdentifier(contract.name)}_Contract_$hash';
    final namespace = synthesizer.generatedNamespace;
    return LeanDefinition._written(
        name,
        [
          '-- Written from the contract ${contract.name}. Do not edit.',
          'import ${LeanSynthesizer.coreModule}',
          if (isFourState) 'import Rohd.FourState',
          for (final module in contract.imports) 'import $module',
          '',
          'namespace $namespace',
          '',
          '$body'.replaceAll(self, name),
          'end $namespace',
          ''
        ].join('\n'),
        hash,
        synthesizer.generatedModulePrefix,
        widthParameters: parameters);
  }

  /// What [submodule], which has a definition and is directly in [top],
  /// is called in the top definition: for one with state, the field of
  /// the top's `State` that holds its state.
  String instanceNameOf(Module submodule) =>
      topDefinition.result.instanceNames[submodule] ??
      (throw LeanSynthesisException(
          '${submodule.name} is not used in $topName.'));

  /// The name of the hardware definition of [submodule] beneath [top].
  String definitionNameOf(Module submodule) =>
      _finalNames[topDefinition.result.synthNameOf(submodule)]!;

  /// The inputs of [module] as the binders of a Lean theorem.
  LeanSynthesisResult _contractResult(Module module) =>
      _contractResults[module] ??= identical(module, top)
          ? topDefinition.result
          : LeanModel(module, synthesizer: synthesizer).topDefinition.result;

  String _parameterBinders(Module module) {
    final names = _contractResult(module).widthParameters;
    return names.isEmpty ? '' : ' {${names.join(' ')} : Nat}';
  }

  String _typeArguments(Module module) =>
      _contractResult(module).widthParameters.map((p) => ' $p').join();

  String _namedParameters(Module module) =>
      _contractResult(module).widthParameters.map((p) => ' ($p := $p)').join();

  String _validityBinder(Module module, String name,
          {bool requiredOnly = false}) =>
      (_contractResult(module).requiresValidity ||
              (!requiredOnly && _contractResult(module).hasExplicitParameters))
          ? ' (hvalid : $name.Valid${_typeArguments(module)})'
          : '';

  String _validityArgument(Module module) =>
      _contractResult(module).requiresValidity ? ' hvalid' : '';

  String get _contractSignalType => isFourState ? 'Rohd.LV' : 'BitVec';

  String _binders(Module module) => module.inputs.entries.map((input) {
        final name = LeanSynthesizer.sanitizeIdentifier(input.key);
        if (name == 's') {
          throw LeanSynthesisException(
              'An input of ${module.definitionName} is called s, which is '
              'what a state is called where contracts are checked.');
        }
        return ' ($name : $_contractSignalType '
            '${_contractResult(module).widthExpressionOf(input.key)})';
      }).join();

  /// The inputs of [module] as the arguments of its definition.
  static String _arguments(Module module) => module.inputs.keys
      .map((input) => ' ${LeanSynthesizer.sanitizeIdentifier(input)}')
      .join();

  /// The state of what [opening] gives its module to behave as that
  /// corresponds to the state `s` of the module, as a Lean term.
  String _stateMap(LeanOpening opening) {
    final given = opening.contract.stateMap;
    if (given != null) {
      return given(opening.module);
    }
    final reference = opening.reference!;
    final has = _closed._contractResult(opening.module).modelStateElements;
    final fields = <String>[];
    for (final field
        in reference.topDefinition.result.modelStateElements.entries) {
      if (field.value is! Logic || has[field.key] is! Logic) {
        throw LeanSynthesisException(
            'What the contract ${opening.contract.name} gives '
            '${opening.module.definitionName} to behave as has a state '
            '${field.key} that is not a register of the same name there: '
            'the contract has to say which state corresponds.');
      }
      fields.add('${field.key} := s.${field.key}');
    }
    return '{ ${fields.join(', ')} }';
  }

  /// What it is for the definition called [impl] to behave as what
  /// [opening] puts in the place of its module: the definition of the
  /// state that corresponds, if there is state, and each thing to be
  /// shown, by a name for it. The inputs are bound by name.
  ({String declarations, Map<String, String> claims}) _behavesAs(
      LeanOpening opening, String impl) {
    final module = opening.module;
    final named = _namedParameters(module);
    final args = '$named${_validityArgument(module)}${_arguments(module)}';
    final reference = opening.reference;
    if (reference == null) {
      final terms = opening.contract.outputs!(module);
      return (
        declarations: '',
        claims: {
          for (final port in module.outputs.keys)
            port: '($impl$args).${LeanSynthesizer.sanitizeIdentifier(port)} = '
                '${terms[port]}'
        }
      );
    }
    final as = opening.name;
    final asArgs = _arguments(reference.top);
    final regionCheck = reference.topDefinition.result.hasExplicitParameters
        ? '''
theorem ${impl}_reference_valid${_parameterBinders(module)}
    (hvalid : $impl.Valid${_typeArguments(module)}) :
    $as.Valid${_typeArguments(module)} := by
  simp only [$impl.Valid, $as.Valid] at *
  omega
'''
        : '';
    final refValidity = reference.topDefinition.result.requiresValidity
        ? ' (${impl}_reference_valid hvalid)'
        : '';
    final asCall = '$as$named$refValidity';
    final cycleCall = '$as.cycle$named$refValidity';
    final absCall = '${impl}_corresponds$named';
    if (!reference.isSequential) {
      return (
        declarations: regionCheck,
        claims: {
          for (final port
              in module.outputs.keys.map(LeanSynthesizer.sanitizeIdentifier))
            port: '($impl$args).$port = ($asCall$asArgs).$port'
        }
      );
    }
    final abs = '${impl}_corresponds';
    final stateArgs = _typeArguments(module);
    return (
      declarations: '''
$regionCheck
/-- The state of ${reference.top.definitionName} that corresponds to a state
of ${module.definitionName}. -/
def $abs${_parameterBinders(module)}
    (s : $impl.State$stateArgs) : $as.State$stateArgs :=
  ${_stateMap(opening)}
''',
      claims: {
        for (final port
            in module.outputs.keys.map(LeanSynthesizer.sanitizeIdentifier))
          'out_$port': '($impl.cycle$named${_validityArgument(module)}'
              ' s${_arguments(module)}).out.$port = '
              '($cycleCall ($absCall s)$asArgs).out.$port',
        for (final port
            in (reference.synthesizer.mooreOutputs(reference.top).toList()
                  ..sort())
                .map(LeanSynthesizer.sanitizeIdentifier))
          'moore_$port':
              '($impl.moore$named${_validityArgument(module)} s).$port'
                  ' = ($as.moore$named$refValidity ($absCall s)).$port',
        'next': '$absCall ($impl.cycle$named${_validityArgument(module)}'
            ' s${_arguments(module)}).next = '
            '($cycleCall ($absCall s)$asArgs).next',
      }
    );
  }

  /// For a model made by [abstracted]: each distinct submodule that a
  /// contract stands for, as a model of its own with the theorem that it
  /// meets the contract, to be added to a set of checks with the other
  /// models given.
  ///
  /// The theorem is about the submodule alone, so it is the same check
  /// under every parent, and is made once.
  List<
      ({
        LeanModel model,
        List<LeanModel> others,
        String body,
        LeanContract contract
      })> get contractObligations {
    final closed = _closed;
    final seen = <String>{};
    return [
      for (final opening in opened)
        if (!_isItsReference(opening) &&
            seen.add(closed.definitionNameOf(opening.module)))
          () {
            final model =
                LeanModel(opening.module, synthesizer: closed.synthesizer);
            final reference = opening.reference;
            final behaves = _behavesAs(opening, model.topName);
            final contract = opening.contract;
            final state = model.isSequential
                ? ' (s : ${model.topName}.State'
                    '${_typeArguments(opening.module)})'
                : '';
            final unfold = [
              ...model.unfoldNames,
              if (reference != null) ...reference.unfoldNames,
              ...contract.specifications,
              if (model.isSequential) ...[
                '${model.topName}_corresponds',
                '${opening.name}.State.mk.injEq'
              ],
            ];
            return (
              model: model,
              others: [if (reference != null) reference],
              contract: contract,
              body: '''
${behaves.declarations}
/-- ${opening.module.definitionName} meets the contract ${contract.name}. -/
theorem ${model.topName}_meets_${LeanSynthesizer.sanitizeIdentifier(contract.name)}${_parameterBinders(opening.module)}${_validityBinder(opening.module, model.topName)}$state${_binders(opening.module)} :
    ${behaves.claims.values.join(' ∧\n    ')} := by
  (try simp only [${unfold.join(', ')}]) <;> (
    ${contract.proof.replaceAll('\n', '\n    ')}
  )
'''
            );
          }()
    ];
  }

  /// Whether the module of [opening] is the very definition that stands
  /// in for it, of which there is then nothing to show.
  bool _isItsReference(LeanOpening opening) =>
      _closed.definitionNameOf(opening.module) == opening.name;

  LeanModel get _closed =>
      abstracts ??
      (throw LeanSynthesisException(
          '$topName was not made from a model of the hardware.'));

  /// For a model made by [abstracted]: the theorem that every output of
  /// the hardware is what it is in this model if each submodule that a
  /// contract stands for meets it, to be checked with the model of the
  /// hardware ([abstracts]) as another model of the check.
  ///
  /// Where there is state, the theorem is of one cycle from any state of
  /// the hardware and the state of this model that corresponds: the
  /// outputs are the same and the next states correspond.
  String get linkCheck {
    final closed = _closed;
    final declarations = <String, String>{};
    final hypotheses = <String, String>{};
    final unfold = <String>{..._nestedUnfold};
    final assumed = <String>{};
    for (final opening in opened) {
      final child = closed.definitionNameOf(opening.module);
      if (_isItsReference(opening) || !assumed.add(child)) {
        continue;
      }
      final behaves = _behavesAs(opening, child);
      if (behaves.declarations.isNotEmpty) {
        declarations[child] = behaves.declarations;
      }
      if (opening.reference == null) {
        // What was written from the terms is unfolded to them.
        unfold.add(opening.name);
      }
      final sequential = opening.reference?.isSequential ?? false;
      for (final claim in behaves.claims.entries) {
        final over = [
          _parameterBinders(opening.module),
          _validityBinder(opening.module, child),
          if (sequential)
            ' (s : $child.State${_typeArguments(opening.module)})',
          if (!claim.key.startsWith('moore_')) _binders(opening.module),
        ].join();
        hypotheses['h_${child}_${claim.key}'] =
            over.isEmpty ? claim.value : '∀$over, ${claim.value}';
      }
    }
    final was = closed.topName;
    final validityDefinitions = {
      for (final definition in [...closed.definitions, ...definitions])
        if (definition._result?.hasExplicitParameters ?? false)
          '${definition.name}.Valid'
    };
    final discharge = validityDefinitions.isEmpty
        ? ''
        : ' (disch := (simp only '
            '[${validityDefinitions.join(', ')}] at hvalid ⊢; '
            "repeat' apply And.intro <;> omega))";
    final named = _namedParameters(top);
    final applied = _arguments(top);
    final validity = _validityArgument(top);
    final abstractValidity = topDefinition.result.requiresValidity
        ? ' (by have := hvalid; '
            'simp only [$was.Valid, $topName.Valid] at *; omega)'
        : '';
    final stateArgs = _typeArguments(top);
    final outputs =
        top.outputs.keys.map(LeanSynthesizer.sanitizeIdentifier).toList();
    final List<String> claims;
    var state = '';
    if (!isSequential) {
      claims = outputs
          .map((output) => '($was$named$validity$applied).$output = '
              '($topName$named$abstractValidity$applied).$output')
          .toList();
      unfold.addAll([was, topName]);
    } else {
      // Each state of this model is the state of the hardware that holds
      // the same register, or the state of the same submodule, or what
      // corresponds to the state of a submodule that is replaced.
      final here = topDefinition.result;
      final there = closed.topDefinition.result;
      final placed = closed.topDefinition.result.modelStateElements;
      final fields = <String>[];
      for (final field in topDefinition.result.modelStateElements.entries) {
        final String from;
        if (field.value is Logic) {
          final register = placed.entries
              .firstWhere((entry) => identical(entry.value, field.value));
          from = 's.${register.key}';
        } else {
          final submodule = here.instanceNames.entries
              .firstWhere((entry) => entry.value == field.key)
              .key;
          final at = 's.${there.instanceNames[submodule]}';
          from = opened.any((opening) =>
                  opening.module == submodule && !_isItsReference(opening))
              ? '${closed.definitionNameOf(submodule)}_corresponds $at'
              : at;
        }
        fields.add('${field.key} := $from');
      }
      final abs = '${was}_corresponds';
      declarations[was] = '''
/-- The state of $topName that corresponds to a state of $was. -/
def $abs${_parameterBinders(top)}
    (s : $was.State$stateArgs) : $topName.State$stateArgs :=
  { ${fields.join(', ')} }
''';
      state = ' (s : $was.State$stateArgs)';
      final cycle =
          '($topName.cycle$named$abstractValidity ($abs$named s)$applied)';
      final implCycle = '($was.cycle$named$validity s$applied)';
      claims = [
        for (final output in outputs)
          '$implCycle.out.$output = $cycle.out.$output',
        '$abs$named $implCycle.next = $cycle.next',
      ];
      unfold.addAll(['$was.cycle', '$topName.cycle', abs]);
    }
    return '''
${declarations.values.join('\n')}
/-- $was is ${top.definitionName} with each submodule that a contract stands
for replaced by what the contract says it behaves as, if each meets it. -/
theorem ${was}_is_$topName
${hypotheses.entries.map((h) => '    (${h.key} : ${h.value})\n').join()}   ${_parameterBinders(top)}${_validityBinder(top, was)}$state${_binders(top)} :
    ${claims.join(' ∧\n    ')} := by
  ${claims.length < 2 ? '' : 'refine ⟨${List.filled(claims.length, '?_').join(', ')}⟩ <;> '}(simp$discharge only [${[
      ...unfold,
      ...hypotheses.keys
    ].join(', ')}] <;> rfl)
''';
  }

  /// The definition for [top].
  LeanDefinition get topDefinition =>
      definitions.firstWhere((d) => identical(d._result?.module, top));

  /// The Lean name of the top definition, e.g. `RippleCarryAdder_W4`.
  String get topName => topDefinition.name;

  /// Fully-qualified Lean name of the top definition.
  String get qualifiedTopName => '${synthesizer.generatedNamespace}.$topName';

  /// Whether the top model is a transition system.
  bool get isSequential => topDefinition.isSequential;

  /// Whether signals are four-state vectors (`Rohd.LV`).
  bool get isFourState => synthesizer.fourState;

  /// The definitions of the four-state operators, for unfolding in proofs
  /// about a four-state model.
  static const List<String> fourStateDefinitions = [
    'Rohd.LV.ofBV', 'Rohd.LV.allX', 'Rohd.LV.known', 'Rohd.LV.isTrue', //
    'Rohd.LV.same', 'Rohd.LV.edge', 'Rohd.LV.ite', 'Rohd.LV.guard',
    'Rohd.LV.not',
    'Rohd.LV.and', 'Rohd.LV.or',
    'Rohd.LV.xor', 'Rohd.LV.andR', 'Rohd.LV.orR', 'Rohd.LV.eq',
    'Rohd.LV.ne', 'Rohd.LV.shlN', 'Rohd.LV.shrN', 'Rohd.LV.sarN',
    'Rohd.LV.shl', 'Rohd.LV.shr', 'Rohd.LV.sar', 'Rohd.LV.mux',
    'Rohd.LV.index', 'Rohd.LV.extract', 'Rohd.LV.append',
    'Rohd.LV.replicate', 'Rohd.LV.matchZ', 'Rohd.LV.ext_iff',
  ];

  /// Names of every generated definition, bottom-up.
  List<String> get definitionNames => definitions.map((d) => d.name).toList();

  /// Lean names that fully unfold the top model's functions.
  ///
  /// For sequential definitions the `cycle`, `out`, `step` and `moore`
  /// helpers are listed instead of the bare name.
  List<String> get unfoldNames => [
        for (final d in definitions)
          if (d.isSequential) ...[
            '${d.name}.cycle',
            '${d.name}.out',
            '${d.name}.step',
            '${d.name}.moore',
          ] else
            d.name,
        for (final opening in opened) ...opening.contract.specifications,
        if (isFourState) ...fourStateDefinitions,
        ...shiftLemmas,
      ];

  /// Lemmas rewriting the model's shifts by a signal, which limit the
  /// amount to the width shifted, to the core operators.
  static const List<String> shiftLemmas = [
    'Rohd.shl_eq',
    'Rohd.shr_eq',
    'Rohd.sar_eq',
  ];

  /// A `simp only [...]` tactic line that unfolds every generated definition.
  String get unfoldTactic => 'simp only [${unfoldNames.join(', ')}]';

  /// A tactic that unfolds every generated definition together with
  /// [specifications], then closes each remaining goal with `bv_decide`.
  ///
  /// Suitable when every width in the goal is concrete. Robust to `simp`
  /// closing the goal on its own.
  String bvDecideTactic({List<String> specifications = const []}) =>
      '(try simp only [${[...unfoldNames, ...specifications].join(', ')}])'
      ' <;> bv_decide';

  /// A Lean check that [theorem] depends on no axioms beyond Lean's three
  /// standard ones, so that it is verified by the kernel alone.
  ///
  /// Proofs closed by `bv_decide`'s SAT solver do not pass this check: their
  /// certificate is validated by compiled code, which is recorded as an
  /// additional axiom.
  String kernelCheckedAudit(String theorem) => '#kernel_checked $theorem\n';

  /// A tactic for goals over symbolic widths: splits every one-bit variable
  /// in the context into its two values, then simplifies with the generated
  /// definitions and [using] (hypotheses or lemmas).
  ///
  /// Destructure state variables first (`obtain ⟨..⟩ := s`) when the goal
  /// depends on one-bit state fields that no hypothesis fixes.
  String bv1CasesTactic({List<String> using = const []}) =>
      'bv1_cases <;> simp [${[...unfoldNames, ...using].join(', ')}]';

  /// The generated definition files.
  List<LeanFile> get files => [
        for (final d in definitions)
          (
            path: '${synthesizer.generatedDirectory}/${d.name}.lean',
            module: d.moduleName,
            contents: d.source,
          )
      ];

  /// A Lean file named [fileName] (without extension) that imports the top
  /// model, [imports], and contains [body].
  ///
  /// [body] is placed inside the generated namespace with `Rohd` and [opens]
  /// opened, so generated definitions and specifications can be referenced
  /// directly.
  LeanFile proofFile(String fileName, String body,
      {List<String> imports = const [], List<String> opens = const []}) {
    final buf = StringBuffer()
      ..writeln('-- Generated by the ROHD LeanModel. Do not edit.');
    for (final module in {..._checkImports(body), ...imports}) {
      buf.writeln('import $module');
    }
    buf
      ..writeln('import ${topDefinition.moduleName}')
      ..writeln()
      ..writeln(checkOptions)
      ..writeln(_checkBlock(body, opens));
    return (
      path: '${synthesizer.generatedDirectory}/$fileName.lean',
      module: '${synthesizer.generatedModulePrefix}.$fileName',
      contents: buf.toString(),
    );
  }

  /// The options under which checks are elaborated, as Lean commands.
  static const checkOptions = '''
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
''';

  /// The hand-written modules that checks in [body] need.
  static List<String> _checkImports(String body) => [
        LeanSynthesizer.preludeModule,
        if (body.contains('bv1_cases') || body.contains('#kernel_checked'))
          LeanSynthesizer.tacticsModule,
      ];

  /// [body] in the generated namespace with `Rohd` and [opens] opened.
  String _checkBlock(String body, List<String> opens) => '''
namespace ${synthesizer.generatedNamespace}
open ${['Rohd', ...opens].join(' ')}

$body

end ${synthesizer.generatedNamespace}
''';

  static List<LeanModel> _modelsOf(LeanSection section) =>
      [section.model, ...section.others];

  /// The hand-written modules that must be imported to check [section].
  static Set<String> sectionImports(LeanSection section) => {
        ..._checkImports(section.body),
        ...section.imports,
        for (final model in _modelsOf(section))
          for (final definition in model.definitions)
            ...definition.libraryImports,
      };

  /// The definitions beneath the top of each model of [sections] that
  /// [defined] does not yet hold, as Lean text; they are added to [defined],
  /// which maps the name of a definition to its text.
  ///
  /// These definitions are named by their content, so one that several
  /// models use is the same in each and need be elaborated once.
  static String sharedDeclarations(
      Iterable<LeanSection> sections, Map<String, String> defined) {
    final buf = StringBuffer();
    for (final section in sections) {
      for (final model in _modelsOf(section)) {
        for (final definition in model.definitions) {
          if (identical(definition, model.topDefinition)) {
            continue;
          }
          final existing = defined[definition.name];
          if (existing == null) {
            defined[definition.name] = definition.declarations;
            buf.writeln(definition.declarations);
          } else if (existing != definition.declarations) {
            throw LeanSynthesisException(
                'Two different definitions are named ${definition.name}.');
          }
        }
      }
    }
    return buf.toString();
  }

  /// The check of [section] as Lean text: the top definition of each of
  /// its models, then its body, in a namespace [name] of their own within
  /// the generated namespace.
  ///
  /// The namespace keeps apart checks that declare the same names, and
  /// models of different hardware that have the same name, so that any
  /// number of checks can be added to one Lean environment. The definitions
  /// beneath the tops are expected in the generated namespace; see
  /// [sharedDeclarations].
  static String sectionBlock(LeanSection section, String name) {
    final namespace = '${section.model.synthesizer.generatedNamespace}.$name';
    final tops = <String, String>{};
    for (final model in _modelsOf(section)) {
      if (model.synthesizer.generatedNamespace !=
          section.model.synthesizer.generatedNamespace) {
        throw LeanSynthesisException(
            'A check relates models of one library; ${model.topName} is '
            'in another.');
      }
      final top = model.topDefinition;
      final existing = tops[top.name];
      if (existing != null && existing != top.inner) {
        throw LeanSynthesisException(
            'Two different models in one check are named ${top.name}.');
      }
      tops[top.name] = top.inner;
    }
    return '''
namespace $namespace
${tops.values.join('\n')}
open ${['Rohd', ...section.opens].join(' ')}

${section.body}

end $namespace
''';
  }

  /// One Lean file named [fileName] (without extension) that checks every
  /// one of [sections] and stands alone: it imports no generated module.
  ///
  /// It holds the definitions the models share, each once, and then each
  /// section's [sectionBlock]. Lean elaborates a file in one process, and
  /// starting that process and loading its imports takes longer than
  /// elaborating a typical generated definition, so checking models this
  /// way is several times cheaper than building [files] and a [proofFile]
  /// as separate modules. The file is placed with the first section's model.
  static LeanFile bundle(String fileName, List<LeanSection> sections) {
    if (sections.isEmpty) {
      throw LeanSynthesisException('A bundle needs at least one section.');
    }
    final buf = StringBuffer()
      ..writeln('-- Generated by the ROHD LeanModel. Do not edit.');
    for (final module in {
      for (final section in sections) ...sectionImports(section)
    }) {
      buf.writeln('import $module');
    }
    buf
      ..writeln()
      ..writeln(checkOptions)
      ..write(sharedDeclarations(sections, {}));
    for (final (index, section) in sections.indexed) {
      buf.write(sectionBlock(section, 'Check${index + 1}'));
    }
    final synthesizer = sections.first.model.synthesizer;
    return (
      path: '${synthesizer.generatedDirectory}/$fileName.lean',
      module: '${synthesizer.generatedModulePrefix}.$fileName',
      contents: buf.toString(),
    );
  }

  // ---------------------------------------------------------------------------
  // Co-simulation against ROHD's own evaluation
  // ---------------------------------------------------------------------------

  /// Records the values currently on [top]'s ports as one test vector.
  ///
  /// For a sequential [top], call this once per clock cycle after the inputs
  /// for that cycle have settled and before the sampling clock edge; the
  /// recorded vectors are then consecutive cycles. All inputs must be fully
  /// known; outputs with `X`/`Z` bits are recorded and later skipped.
  void recordVector() {
    _requireTwoState('recordVector');
    final inputs = [for (final i in top.inputs.values) i.value];
    for (final (index, value) in inputs.indexed) {
      if (!value.isValid) {
        throw LeanSynthesisException(
            'Input ${top.inputs.keys.elementAt(index)} is $value; all inputs '
            'must be driven to known values to record a vector.');
      }
    }
    _vectors.add((
      inputs: inputs,
      outputs: [for (final o in top.outputs.values) o.value],
    ));
  }

  /// A four-state model predicts a SystemVerilog simulation, which ROHD's
  /// simulator does not always match when a value is unknown.
  void _requireTwoState(String method) {
    if (isFourState) {
      throw LeanSynthesisException(
          "$method compares a model with ROHD's simulator; compare the "
          'four-state model $topName with a SystemVerilog simulation and '
          'record its vectors with addVector.');
    }
  }

  /// Records a vector observed elsewhere (in a SystemVerilog simulation of
  /// [top], for instance): the value of every input and output, by port
  /// name. For a sequential [top] the vectors are consecutive cycles from
  /// the start of that simulation, or consecutive settled input events when
  /// [LeanSynthesizer.eventDriven] is enabled.
  void addVector(
      Map<String, LogicValue> inputs, Map<String, LogicValue> outputs) {
    LogicValue of(Map<String, LogicValue> values, String port, Logic signal) {
      final value = values[port];
      if (value == null || value.width != signal.width) {
        throw LeanSynthesisException(
            'A vector for $topName needs a ${signal.width}-bit value for '
            '$port.');
      }
      return value;
    }

    _vectors.add((
      inputs: [for (final e in top.inputs.entries) of(inputs, e.key, e.value)],
      outputs: [
        for (final e in top.outputs.entries) of(outputs, e.key, e.value)
      ],
    ));
  }

  /// Discards all recorded vectors.
  void clearVectors() => _vectors.clear();

  /// The vectors recorded so far, for replaying against another simulator.
  List<LeanVector> get vectors => [
        for (final v in _vectors)
          (
            inputs: Map.fromIterables(top.inputs.keys, v.inputs),
            outputs: Map.fromIterables(top.outputs.keys, v.outputs),
          )
      ];

  /// The number of recorded vectors in which output [port] was fully known.
  int validOutputSamples(String port) {
    final index = top.outputs.keys.toList().indexOf(port);
    return _vectors.where((v) => v.outputs[index].isValid).length;
  }

  /// Lean `#guard` checks that the model reproduces every recorded vector.
  ///
  /// For a combinational [top] each vector is checked independently. For a
  /// sequential [top] the vectors are replayed as consecutive cycles from
  /// `init`; [label] names the generated stimulus definition. Outputs that
  /// ROHD reported as `X`/`Z` are not compared, so the model is checked
  /// wherever ROHD's two-state behavior is defined.
  String vectorGuards({String label = 'trace'}) {
    if (_vectors.isEmpty) {
      throw LeanSynthesisException('No vectors have been recorded.');
    }
    if (top.outputs.isEmpty) {
      throw LeanSynthesisException(
          '$topName has no outputs to compare with its model.');
    }
    return isSequential ? _traceGuards(label) : _tableGuards();
  }

  String _field(String port) => LeanSynthesizer.sanitizeIdentifier(port);

  /// The numbers encoding [value] in a row of a table: itself, or `x` when
  /// [unknown] says so, for a two-state model; its `val` and `inv` vectors
  /// for a four-state one.
  List<Object> _numbers(LogicValue value, {bool unknown = false}) {
    if (isFourState) {
      final (bits, invalid) = LeanSynthesizer.rails(value);
      return [bits, invalid];
    }
    return [if (unknown) 'x' else value.toBigInt()];
  }

  /// How many numbers encode one value in a row of a table.
  int get _columns => isFourState ? 2 : 1;

  /// The rows of [vectors] as text for `Rohd.table?`: the inputs, then the
  /// outputs, with `x` for those a two-state simulation left unknown.
  String _vectorRows(
          Iterable<({List<LogicValue> inputs, List<LogicValue> outputs})>
              vectors) =>
      [
        for (final v in vectors)
          [
            ...v.inputs.expand(_numbers),
            ...v.outputs
                .expand((value) => _numbers(value, unknown: !value.isValid)),
          ].join(' ')
      ].join('\n');

  /// A term for value [index] of a row held in array `v`, as a signal of
  /// [width] bits.
  String _decoded(int index, int width) => isFourState
      ? 'Rohd.LV.mk (BitVec.ofNat $width v[${2 * index}]!) '
          '(BitVec.ofNat $width v[${2 * index + 1}]!)'
      : 'BitVec.ofNat $width v[$index]!';

  /// Terms comparing each output field of `y` with the recorded value in
  /// array `e`.
  String get _outputsAgree => [
        for (final (index, port) in top.outputs.keys.indexed)
          if (isFourState)
            'Rohd.LV.agrees e[${2 * index}]! e[${2 * index + 1}]! '
                'y.${_field(port)}'
          else
            'Rohd.agrees e[$index]! y.${_field(port)}'
      ].join(' && ');

  String _tableGuards() {
    const rowsPerGuard = 256;
    final inputs = top.inputs.values.toList();
    final width = _columns * (inputs.length + top.outputs.length);
    final args = [
      for (final (index, input) in inputs.indexed)
        ' (${_decoded(index, input.width)})'
    ].join();
    final buf = StringBuffer();
    for (var start = 0; start < _vectors.length; start += rowsPerGuard) {
      final chunk =
          _vectors.sublist(start, min(start + rowsPerGuard, _vectors.length));
      buf
        ..writeln('#guard (Rohd.table? ${chunk.length} '
            '${_columns * inputs.length} $width "')
        ..writeln(_vectorRows(chunk))
        ..writeln('").any (·.all fun (v, e) =>')
        ..writeln(
            '  let y := $topName$_explicitWidthArgs$_concreteValidity$args')
        ..writeln('  $_outputsAgree)');
    }
    return buf.toString();
  }

  /// The concrete widths to substitute for the top definition's symbolic
  /// width parameters, as Lean application arguments.
  String get _concreteWidthArgs {
    final result = topDefinition.result;
    return result.widthParameterValues.values.map((value) => ' $value').join();
  }

  String get _explicitWidthArgs => topDefinition.result.hasExplicitParameters
      ? topDefinition.result.widthParameterValues.entries
          .map((entry) => ' (${entry.key} := ${entry.value})')
          .join()
      : '';

  String get _concreteValidity => topDefinition.result.requiresValidity
      ? ' (by unfold $topName.Valid; decide'
          ' : $topName.Valid$_concreteWidthArgs)'
      : '';

  /// The top definition's structure [suffix], applied to concrete widths.
  String _topType(String suffix) {
    final widthArgs = _concreteWidthArgs;
    return widthArgs.isEmpty
        ? '$topName.$suffix'
        : '($topName.$suffix$widthArgs)';
  }

  /// A literal of the top definition's `In` structure whose fields are the
  /// elements of array `v` from [offset] on.
  String _inputsDecoded(int offset) {
    final identifiers = topDefinition.result.inputIdentifiers;
    final fields = top.inputs.entries.indexed.map((entry) {
      final (index, input) = entry;
      final value = _decoded(offset + index, input.value.width);
      return '${identifiers[input.key]!} := $value';
    });
    return '{ ${fields.join(', ')} }';
  }

  String _traceGuards(String label) {
    final inputs = _columns * top.inputs.length;
    final buf = StringBuffer()
      ..writeln('#guard (Rohd.table? ${_vectors.length} $inputs '
          '${inputs + _columns * top.outputs.length} "')
      ..writeln(_vectorRows(_vectors))
      ..writeln('").any fun $label =>')
      ..writeln('  let inputs : List ${_topType('In')} :=')
      ..writeln('    $label.map fun (v, _) => ${_inputsDecoded(0)}')
      ..writeln('  (($topName.run$_explicitWidthArgs$_concreteValidity'
          ' $topName.init inputs).zip $label).all')
      ..writeln('    fun (y, _, e) => $_outputsAgree');
    return buf.toString();
  }

  /// Drives every combination of input values onto a combinational [top],
  /// records ROHD's outputs, and returns the [vectorGuards] checking the
  /// model against all of them. The vectors remain available in [vectors].
  ///
  /// The inputs must be driven by free signals (they are assigned with
  /// `put`). Throws if the inputs total more than [maxInputBits] bits.
  String exhaustiveGuards({int maxInputBits = 12}) {
    if (isSequential) {
      throw LeanSynthesisException(
          'exhaustiveGuards requires a combinational top module.');
    }
    final inputs = top.inputs.values.toList();
    final totalBits = inputs.fold(0, (sum, i) => sum + i.width);
    if (totalBits > maxInputBits) {
      throw LeanSynthesisException(
          '$topName has $totalBits input bits, more than the limit of '
          '$maxInputBits for exhaustive co-simulation.');
    }
    clearVectors();
    for (var assignment = 0; assignment < (1 << totalBits); assignment++) {
      var shift = 0;
      for (final input in inputs) {
        _drive(
            input,
            LogicValue.ofInt(
                (assignment >> shift) & ((1 << input.width) - 1), input.width));
        shift += input.width;
      }
      recordVector();
    }
    return vectorGuards();
  }

  /// Values that sit on the boundaries of a [width]-bit signal and of the
  /// 32- and 64-bit representations that simulators switch between.
  static List<BigInt> _corners(int width) {
    final max = (BigInt.one << width) - BigInt.one;
    BigInt pow2(int n) => BigInt.one << n;
    final candidates = [
      BigInt.zero,
      BigInt.one,
      max,
      pow2(width - 1),
      max >> 1,
      if (width > 32) ...[pow2(32) - BigInt.one, pow2(32)],
      if (width >= 64) ...[pow2(63), pow2(63) - BigInt.one],
      if (width > 64) ...[
        pow2(64) - BigInt.one,
        pow2(64),
        pow2(64) + BigInt.one
      ],
    ];
    final seen = <BigInt>{};
    return [
      for (final c in candidates)
        if (seen.add(c & max)) c & max
    ];
  }

  static BigInt _randomBits(Random rng, int width) {
    var value = BigInt.zero;
    for (var bits = 0; bits < width; bits += 16) {
      value = (value << 16) | BigInt.from(rng.nextInt(1 << 16));
    }
    return value & ((BigInt.one << width) - BigInt.one);
  }

  /// Drives a sample of input values onto a combinational [top] that is too
  /// wide to exhaust, records ROHD's outputs, and returns the [vectorGuards]
  /// checking the model against them. The vectors remain in [vectors].
  ///
  /// The sample is every combination of boundary values of the inputs (zero,
  /// one, all ones, the sign bit, and values either side of 2^32 and 2^64),
  /// up to [maxCorners] combinations, followed by [random] seeded random
  /// vectors. An input listed in [values] takes only those values.
  String sampledGuards(
      {int random = 48,
      int seed = 1,
      int maxCorners = 160,
      Map<String, List<BigInt>> values = const {}}) {
    if (isSequential) {
      throw LeanSynthesisException(
          'sampledGuards requires a combinational top module.');
    }
    final rng = Random(seed);
    final names = top.inputs.keys.toList();
    final widths = [for (final input in top.inputs.values) input.width];
    final pools = [
      for (final (index, name) in names.indexed)
        values[name] ?? _corners(widths[index])
    ];
    void apply(List<BigInt> assignment) {
      for (final (index, name) in names.indexed) {
        driveInput(name, LogicValue.ofBigInt(assignment[index], widths[index]));
      }
      recordVector();
    }

    clearVectors();
    final combinations = pools.fold(1, (count, pool) => count * pool.length);
    for (var k = 0; k < min(combinations, maxCorners); k++) {
      final assignment = <BigInt>[];
      var remaining = k;
      for (final pool in pools) {
        if (combinations <= maxCorners) {
          assignment.add(pool[remaining % pool.length]);
          remaining ~/= pool.length;
        } else {
          assignment.add(pool[rng.nextInt(pool.length)]);
        }
      }
      apply(assignment);
    }
    for (var k = 0; k < random; k++) {
      final assignment = <BigInt>[];
      for (final (index, name) in names.indexed) {
        final pool = pools[index];
        assignment.add(values.containsKey(name)
            ? pool[rng.nextInt(pool.length)]
            : _randomBits(rng, widths[index]));
      }
      apply(assignment);
    }
    return vectorGuards();
  }

  // ---------------------------------------------------------------------------
  // Exhaustive transition checking of sequential models
  // ---------------------------------------------------------------------------

  /// Every register of [module], as the path of `State` field names leading
  /// to it and the signal holding its simulated value.
  List<({List<String> path, Logic signal})> _registers(Module module,
      [List<String> prefix = const []]) {
    final registers = <({List<String> path, Logic signal})>[];
    synthesizer.stateElements(module).forEach((field, element) {
      final path = [...prefix, field];
      if (element is Module) {
        registers.addAll(_registers(element, path));
      } else {
        registers.add((path: path, signal: element as Logic));
      }
    });
    return registers;
  }

  late final List<({List<String> path, Logic signal})> _stateRegisters =
      _registers(top);

  /// The total number of state bits in the model.
  int get stateBits =>
      _stateRegisters.fold(0, (sum, r) => sum + r.signal.width);

  /// Forces the simulated registers of [top] to the state encoded by
  /// [value], whose bits are assigned to the registers in order.
  ///
  /// The registers keep the deposited values until a clock edge or an
  /// asynchronous reset updates them, so the transition out of any state can
  /// be simulated. The deposited state is the one the next
  /// [beginTransition] records.
  void depositState(BigInt value) {
    _requireTwoState('depositState');
    var remaining = value;
    for (final register in _stateRegisters) {
      final width = register.signal.width;
      final mask = (BigInt.one << width) - BigInt.one;
      register.signal.put(LogicValue.ofBigInt(remaining & mask, width));
      remaining >>= width;
    }
    _depositedState = _readState();
  }

  Object? _depositedState;

  /// The current simulated state as a nested map of `State` field names, or
  /// `null` if any register is not fully known.
  Object? _readState() {
    final state = <String, Object>{};
    for (final register in _stateRegisters) {
      final value = register.signal.value;
      if (!value.isValid) {
        return null;
      }
      var node = state;
      for (final field in register.path.sublist(0, register.path.length - 1)) {
        node = node.putIfAbsent(field, () => <String, Object>{})
            as Map<String, Object>;
      }
      node[register.path.last] = value;
    }
    return state;
  }

  bool _transitionPending = false;

  /// Records the state, inputs, and outputs of [top] as the start of one
  /// transition; call before the sampling clock edge, once the state and
  /// inputs for it have been set and the outputs have settled.
  ///
  /// The state recorded is the one last deposited with [depositState], if
  /// any, and otherwise the present one. Inputs applied after a deposit may
  /// change the registers at once (an asynchronous reset does); the model
  /// must then predict the outputs from the deposited state.
  ///
  /// All inputs must be fully known. If ROHD reports the state or any output
  /// as unknown (as it does, for instance, in a state machine's unused
  /// encodings), the transition is not compared and is counted in
  /// [skippedTransitions].
  void beginTransition() {
    _requireTwoState('beginTransition');
    final inputs = [for (final i in top.inputs.values) i.value];
    if (inputs.any((v) => !v.isValid)) {
      throw LeanSynthesisException(
          'A transition of $topName cannot start from unknown inputs.');
    }
    final state = _depositedState ?? _readState();
    _depositedState = null;
    final outputs = [for (final o in top.outputs.values) o.value];
    _transitionPending = state != null && outputs.every((v) => v.isValid);
    if (_transitionPending) {
      _transitions
          .add((state: state!, inputs: inputs, outputs: outputs, next: null));
    }
  }

  /// Records the state reached by the transition begun with
  /// [beginTransition]; call after the clock edge has updated the registers.
  ///
  /// A transition whose resulting state is not fully known is dropped and
  /// counted in [skippedTransitions].
  void endTransition() {
    if (!_transitionPending) {
      _skippedTransitions++;
      return;
    }
    _transitionPending = false;
    final started = _transitions.removeLast();
    final next = _readState();
    if (next == null) {
      _skippedTransitions++;
      return;
    }
    _transitions.add((
      state: started.state,
      inputs: started.inputs,
      outputs: started.outputs,
      next: next,
    ));
  }

  /// The number of transitions not compared because ROHD reported the
  /// state, an output, or the resulting state as unknown.
  int get skippedTransitions => _skippedTransitions;

  /// The number of transitions recorded with [beginTransition] and
  /// [endTransition].
  int get recordedTransitions => _transitions.length;

  /// The recorded transitions as the edges of a state graph: the state each
  /// starts in and reaches, as keys comparable with [stateKey], and the
  /// inputs, by port name, that take it.
  List<({String state, Map<String, LogicValue> inputs, String next})>
      get transitionTable => [
            for (final t in _transitions)
              (
                state: _stateLiteral(t.state),
                inputs: Map.fromIterables(top.inputs.keys, t.inputs),
                next: _stateLiteral(t.next!),
              )
          ];

  /// A key identifying the present simulated state, or `null` if any
  /// register is not fully known.
  String? get stateKey {
    final state = _readState();
    return state == null ? null : _stateLiteral(state);
  }

  static String _stateLiteral(Object state) {
    if (state is LogicValue) {
      return LeanSynthesizer.literal(state);
    }
    final fields = (state as Map<String, Object>)
        .entries
        .map((e) => '${e.key} := ${_stateLiteral(e.value)}');
    return '{ ${fields.join(', ')} }';
  }

  /// The values of the registers in [state], in the order of
  /// [_stateRegisters].
  List<LogicValue> _stateValues(Object state) => [
        for (final register in _stateRegisters)
          register.path.fold<Object>(
                  state, (node, field) => (node as Map<String, Object>)[field]!)
              as LogicValue
      ];

  /// A literal of the top definition's `State` structure whose registers
  /// are the elements of array `v` from [offset] on.
  String _stateDecoded(int offset) {
    final state = <String, Object>{};
    for (final (index, register) in _stateRegisters.indexed) {
      var node = state;
      for (final field in register.path.sublist(0, register.path.length - 1)) {
        node = node.putIfAbsent(field, () => <String, Object>{})
            as Map<String, Object>;
      }
      node[register.path.last] =
          _decoded(offset + index, register.signal.width);
    }
    String render(Object node) => node is String
        ? node
        : '{ ${(node as Map<String, Object>).entries.map((e) => '${e.key} := '
            '${render(e.value)}').join(', ')} }';
    return render(state);
  }

  /// Lean `#guard` checks that, for every recorded transition, one `cycle`
  /// of the model from the recorded state and inputs yields exactly the
  /// recorded outputs and next state.
  String transitionGuards() {
    if (_transitions.isEmpty) {
      throw LeanSynthesisException('No transitions have been recorded.');
    }
    const rowsPerGuard = 256;
    final registers = _stateRegisters.length;
    final inputs = top.inputs.length;
    final outputsAt = registers + inputs;
    final nextAt = outputsAt + top.outputs.length;
    final width = nextAt + registers;
    final outputs = top.outputs.entries.indexed.map((entry) {
      final (index, output) = entry;
      final value = _decoded(outputsAt + index, output.value.width);
      return '${_field(output.key)} := $value';
    }).join(', ');
    final rows = [
      for (final t in _transitions)
        [
          ..._stateValues(t.state),
          ...t.inputs,
          ...t.outputs,
          ..._stateValues(t.next!),
        ].map((value) => value.toBigInt()).join(' ')
    ];
    final buf = StringBuffer();
    for (var start = 0; start < rows.length; start += rowsPerGuard) {
      final chunk = rows.sublist(start, min(start + rowsPerGuard, rows.length));
      buf
        ..writeln('#guard (Rohd.table? ${chunk.length} $width $width "')
        ..writeln(chunk.join('\n'))
        ..writeln('").any (·.all fun (v, _) =>')
        ..writeln('  let s : ${_topType('State')} := ${_stateDecoded(0)}')
        ..writeln('  let i : ${_topType('In')} := ${_inputsDecoded(registers)}')
        ..writeln('  let o : ${_topType('Out')} := { $outputs }')
        ..writeln('  let n : ${_topType('State')} := ${_stateDecoded(nextAt)}')
        ..writeln('  $topName.cycleIn$_explicitWidthArgs$_concreteValidity'
            ' s i == { out := o, next := n })');
    }
    return buf.toString();
  }

  /// Discards all recorded transitions.
  void clearTransitions() {
    _transitions.clear();
    _skippedTransitions = 0;
  }

  /// Drives input [port] of [top] to [value] by assigning the free signal
  /// (or, for a structure, the signals) connected to it.
  void driveInput(String port, LogicValue value) {
    final input = top.inputs[port];
    if (input == null) {
      throw LeanSynthesisException('$topName has no input named $port.');
    }
    _drive(input, value);
  }

  static void _drive(Logic port, LogicValue value) {
    if (port.width == 0) {
      // An empty field of a structure, which may be driven by a constant.
      return;
    }
    final source = port.srcConnection;
    if (source != null) {
      source.put(value);
      return;
    }
    if (port is LogicStructure) {
      var offset = 0;
      for (final element in port.elements) {
        _drive(element, value.getRange(offset, offset + element.width));
        offset += element.width;
      }
      return;
    }
    throw LeanSynthesisException('Input ${port.name} has no driver to set.');
  }
}
