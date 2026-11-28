// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_synthesizer.dart
// A [Synthesizer] that emits executable Lean 4 models of modules.
//
// 2026 November 24
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';

/// Thrown when a [Module] uses a construct the [LeanSynthesizer] cannot model.
class LeanSynthesisException extends RohdException {
  /// Creates an exception explaining why Lean synthesis failed.
  LeanSynthesisException(super.message);
}

/// What the users of a module may rely on: what each of its outputs is of
/// its inputs.
///
/// A contract stands for every module that [appliesTo] accepts, so what is
/// proved of a parent from the contracts of its submodules holds whichever
/// modules are put there, once each is shown to meet its contract.
class LeanContract {
  /// What the contract is called in the names of its checks.
  final String name;

  /// Whether this is the contract of a module.
  final bool Function(Module module) appliesTo;

  /// What each output of a module is, by the name of its port: a Lean term
  /// over the names of the input ports.
  final Map<String, String> Function(Module module) outputs;

  /// The hand-written Lean modules that the terms need.
  final List<String> imports;

  /// The namespaces in which the terms are written.
  final List<String> opens;

  /// The definitions in the terms that a proof unfolds.
  final List<String> specifications;

  /// A contract called [name].
  const LeanContract(this.name,
      {required this.appliesTo,
      required this.outputs,
      this.imports = const [],
      this.opens = const [],
      this.specifications = const []});
}

/// A submodule that a model replaces by what its contract says of it.
///
/// It gives the submodule, its contract, the name of each of its inputs in
/// the terms of the contract with the type of each, in the order of its
/// ports, and what the contract says each output is, by the name of its
/// field.
typedef LeanOpening = ({
  Module module,
  LeanContract contract,
  List<({String name, String type})> inputs,
  Map<String, String> outputs,
});

/// A [Synthesizer] that produces an executable Lean 4 model for each
/// hierarchical [Module] definition.
///
/// Every signal is modeled as a two-state `BitVec`. Combinational modules
/// become a function from inputs to an `Out` structure. Modules containing
/// state (a [FlipFlop] or [Sequential] anywhere beneath them) become a
/// transition system with a `State` structure, a `cycle` function returning
/// the current outputs and the next state, and `out`/`step`/`moore`/`run`
/// helpers derived from it.
///
/// Gates, [Mux], [BusSubset], [Concat], [FlipFlop], [Combinational] and
/// [Sequential] are inlined into the enclosing module's definition rather
/// than emitted as separate Lean definitions. State fields are named after
/// the enclosing-module signals they drive so that specifications can refer
/// to them directly.
///
/// A register with an asynchronous reset reads as its reset value while the
/// reset is asserted, so its outputs depend on the reset input within the
/// cycle; the reset value must be constant.
///
/// With [fourState] every signal is instead a four-state `Rohd.LV`, and the
/// model follows the SystemVerilog rules for `X` and `Z`.
///
/// Modeling caveats (all two-state): `X`/`Z` values are not representable,
/// division by zero follows Lean `BitVec` semantics (zero), each
/// [Sequential] is assumed to have one clock, and a [Combinational] receiver
/// that is not assigned on some path evaluates to zero on that path.
class LeanSynthesizer extends Synthesizer {
  /// The Lean module providing the lemmas and tactics used to check
  /// generated definitions.
  static const String preludeModule = 'Rohd.Prelude';

  /// The Lean module providing `bv1_cases` and `#kernel_checked`, which are
  /// written against Lean's elaborator. Loading that takes half a second,
  /// so a file of proofs imports this only when it uses them.
  static const String tacticsModule = 'Rohd.Tactics';

  /// The Lean module providing the definitions that generated definitions
  /// refer to. It imports nothing, so that the many files of a large design
  /// each start quickly.
  static const String coreModule = 'Rohd.Core';

  /// The Lean library (top-level namespace and directory) that generated
  /// definitions are placed beneath, as `<library>.Gen`.
  final String library;

  /// Whether constants containing `X` or `Z` bits are modeled as zero.
  ///
  /// When `false` (the default), such constants raise a
  /// [LeanSynthesisException], since a two-state model cannot represent them
  /// faithfully. Enabling this is appropriate when the `X` marks a don't-care
  /// (for example, read data from an empty buffer) and the properties being
  /// proved do not depend on it.
  final bool invalidConstantsAsZero;

  /// Whether signals used only in ways that are the same at every width are
  /// given a symbolic width instead of their concrete width.
  ///
  /// Such a signal flows only through module ports, [Mux] data inputs,
  /// [FlipFlop]s, conditional assignments, constants, and the bitwise,
  /// arithmetic, comparison, reduction (AND and OR) and shift gates. Slicing,
  /// concatenating, extending, indexing, or XOR-reducing a signal fixes its
  /// width. Each group of connected symbolic signals shares one implicit
  /// `Nat` parameter (named `w_<port>` after its first input port), so a
  /// theorem proved about the generated definition holds for every width.
  ///
  /// A theorem about the definition applies to an instance of the design
  /// exactly when that instance produces the same definition (the same
  /// content hash): a generator that chooses a constant, a shift amount or
  /// a structure from the width yields a different one.
  final bool genericWidths;

  /// Whether signals are modeled as four-state vectors (`Rohd.LV`), each
  /// bit `0`, `1`, `X`, or `Z`, following the SystemVerilog rules for the
  /// SystemVerilog that ROHD generates, instead of two-state `BitVec`s.
  ///
  /// Such a model predicts a SystemVerilog simulation of the design for any
  /// inputs, known or not. A condition that is `X` or `Z` is false: an `If`
  /// takes its else branch and a register is neither enabled nor reset.
  /// Constants may contain `X` and `Z`, and registers start as `X`.
  ///
  /// Not modeled: a [Combinational] receiver left unassigned on some path
  /// (a latch in SystemVerilog) is `X` there, and an asynchronous reset is
  /// modeled only while it is known.
  ///
  /// Four-state definitions are named with [definitionSuffix], so that the
  /// two-state and four-state models of a design can be used together.
  final bool fourState;

  /// Creates a synthesizer emitting Lean 4 models.
  LeanSynthesizer({
    this.library = 'Rohd',
    this.invalidConstantsAsZero = false,
    this.genericWidths = false,
    this.fourState = false,
  });

  /// The Lean module defining four-state vectors.
  static const String fourStateModule = 'Rohd.FourState';

  /// Appended to the name of every definition this synthesizer generates.
  String get definitionSuffix => fourState ? '_4s' : '';

  /// The most fields a generated structure may have and still be given an
  /// `ext` lemma and decidable equality.
  ///
  /// Statements about a larger structure are made field by field.
  static const maxExtensionalFields = 16;

  /// The Lean namespace into which generated definitions are placed.
  String get generatedNamespace => '$library.Gen';

  /// The Lean module prefix used for `import` lines of generated files.
  String get generatedModulePrefix => '$library.Gen';

  /// The directory, relative to the Lean project root, for generated files.
  String get generatedDirectory => '$library/Gen';

  /// Output port names of each modeled sequential [Module] whose value
  /// depends only on state (Moore outputs), recorded as models are built.
  final Expando<Set<String>> _mooreOutputs = Expando('mooreOutputs');

  /// For each output port name of each modeled [Module], the names of the
  /// input ports its value in a cycle depends on.
  final Expando<Map<String, Set<String>>> _outputSupport =
      Expando('outputSupport');

  /// The symbolic-width signature of each modeled [Module].
  final Expando<_WidthSignature> _signatures = Expando('widthSignatures');

  /// What holds each field of each modeled [Module]'s `State` structure.
  final Expando<Map<String, Object>> _stateElements = Expando('stateElements');

  /// What holds each field of [module]'s `State` structure, keyed by field
  /// name, once [module] has been modeled by this synthesizer.
  ///
  /// A value is either the [Logic] whose simulated value is that register's
  /// contents, or the child [Module] whose own state the field contains.
  Map<String, Object> stateElements(Module module) =>
      Map.unmodifiable(_stateElements[module] ?? const {});

  /// Whether [module] is modeled inline inside its parent rather than as a
  /// separate Lean definition.
  static bool isInlinedPrimitive(Module module) =>
      module is NotGate ||
      module is And2Gate ||
      module is Or2Gate ||
      module is Xor2Gate ||
      module is Add ||
      module is Subtract ||
      module is Multiply ||
      module is Divide ||
      module is Modulo ||
      module is Power ||
      module is Equals ||
      module is NotEquals ||
      module is LessThan ||
      module is GreaterThan ||
      module is LessThanOrEqual ||
      module is GreaterThanOrEqual ||
      module is AndUnary ||
      module is OrUnary ||
      module is XorUnary ||
      module is RShift ||
      module is ARShift ||
      module is LShift ||
      module is Mux ||
      module is BusSubset ||
      module is Concat ||
      module is ReplicationOp ||
      module is IndexGate ||
      module is Passthrough ||
      module is Combinational ||
      module is Sequential ||
      (module is FlipFlop && module.q is! LogicStructure);

  /// Sanitizes a ROHD port or signal [name] into the Lean identifier the
  /// generated model uses for it (before any uniquification).
  static String sanitizeIdentifier(String name) =>
      _LeanModuleBuilder._sanitize(name);

  /// The Lean literal for a fully-known [value], e.g. `5#4`.
  static String literal(LogicValue value) {
    if (!value.isValid) {
      throw LeanSynthesisException('Value $value has X/Z bits.');
    }
    return '${value.toBigInt()}#${value.width}';
  }

  /// The two bit vectors encoding [value] as a `Rohd.LV`: its `val` bits,
  /// and its `inv` bits, set where the bit is `X` (`val` clear) or `Z`
  /// (`val` set).
  static (BigInt, BigInt) rails(LogicValue value) {
    var bits = BigInt.zero;
    var unknown = BigInt.zero;
    for (var i = 0; i < value.width; i++) {
      final bit = value[i];
      if (bit == LogicValue.one || bit == LogicValue.z) {
        bits |= BigInt.one << i;
      }
      if (!bit.isValid) {
        unknown |= BigInt.one << i;
      }
    }
    return (bits, unknown);
  }

  /// The Lean literal for [value] as a `Rohd.LV`.
  static String fourStateLiteral(LogicValue value) {
    final (bits, unknown) = rails(value);
    return '(Rohd.LV.mk $bits#${value.width} $unknown#${value.width})';
  }

  /// Whether [module] contains any state anywhere in its hierarchy.
  static bool isSequential(Module module) =>
      module is FlipFlop ||
      module is Sequential ||
      module.subModules.any(isSequential);

  @override
  bool generatesDefinition(Module module) => !isInlinedPrimitive(module);

  @override
  SynthesisResult synthesize(Module module,
          String Function(Module module) getInstanceTypeOfModule) =>
      LeanSynthesisResult(module, getInstanceTypeOfModule, this);
}

/// The Lean model of one [Module] definition.
class LeanSynthesisResult extends SynthesisResult {
  /// Placeholder for this definition's own (not yet uniquified) name.
  static const String selfToken = '\u0000SELF\u0000';

  /// Wraps a synthesis-time type name of a child definition in a placeholder
  /// so that final (content-addressed) names can be substituted later.
  static String childToken(String synthName) => '\u0000T:$synthName\u0000';

  static final RegExp _childTokenPattern = RegExp('\u0000T:([^\u0000]*)\u0000');

  /// The synthesizer (and its options) that produced this result.
  final LeanSynthesizer synthesizer;

  /// The contracts by which submodules are replaced.
  final List<LeanContract> contracts;

  late final _LeanModuleBuilder _builder = _LeanModuleBuilder.analyze(module,
      (m) => childToken(getInstanceTypeOfModule(m)), selfToken, synthesizer,
      contracts: contracts);

  String get _template => _builder.source;

  /// Builds the Lean model of [module].
  ///
  /// With [contracts], each submodule that one of them applies to is
  /// replaced by what the contract says of it: the model is of [module]
  /// whatever is put there that meets the contract. The definition is then
  /// in two parts, `open`, which takes each such submodule as a function,
  /// and the definition itself, which gives `open` the contracts.
  LeanSynthesisResult(
      super.module, super.getInstanceTypeOfModule, this.synthesizer,
      {this.contracts = const []});

  /// This model with each submodule that one of [contracts] applies to
  /// replaced by what the contract says of it.
  LeanSynthesisResult abstracted(List<LeanContract> contracts) =>
      LeanSynthesisResult(module, getInstanceTypeOfModule, synthesizer,
          contracts: contracts);

  /// The submodules replaced by what their contracts say.
  List<LeanOpening> get opened => List.unmodifiable(_builder._opened);

  /// The synthesis-time type name of the definition of [submodule].
  String synthNameOf(Module submodule) => getInstanceTypeOfModule(submodule);

  /// Whether the generated model is a transition system (has state).
  bool get isSequential => LeanSynthesizer.isSequential(module);

  /// Names of the implicit symbolic-width parameters of this definition, in
  /// declaration order; empty unless [LeanSynthesizer.genericWidths] found
  /// signals whose width can be symbolic.
  List<String> get widthParameters => List.unmodifiable(_builder.widthParams);

  /// The Lean identifier used for each input port, keyed by port name.
  Map<String, String> get inputIdentifiers => {
        for (final e in module.inputs.entries)
          e.key: _builder._inputNames[e.value]!
      };

  /// The symbolic-width parameter name of port [name] (an input or output),
  /// or `null` when that port has a concrete width.
  String? widthParameterOf(String name) {
    final port = module.inputs[name] ?? module.outputs[name];
    return port == null ? null : _builder.widthParamOf(port);
  }

  /// Synthesis-time type names of the child definitions this one references.
  Set<String> get childSynthNames =>
      _childTokenPattern.allMatches(_template).map((m) => m[1]!).toSet();

  /// The Lean source with children named via [childNames] (keyed by their
  /// synthesis-time type name) and this definition named [selfName].
  String resolve(String selfName, Map<String, String> childNames) => _template
      .replaceAllMapped(_childTokenPattern, (m) => childNames[m[1]!]!)
      .replaceAll(selfToken, selfName);

  /// The Lean source text for this definition using synthesis-time names.
  String get leanSource =>
      resolve(instanceTypeName, {for (final c in childSynthNames) c: c});

  @override
  bool matchesImplementation(SynthesisResult other) =>
      other is LeanSynthesisResult && other._template == _template;

  @override
  int get matchHashCode => _template.hashCode;

  @override
  List<SynthFileContents> toSynthFileContents() => [
        SynthFileContents(
          name: '$instanceTypeName.lean',
          description: 'Lean 4 model of ${module.definitionName}',
          contents: leanSource,
        )
      ];
}

/// A small identifier uniquifier for one Lean definition's scope.
class _Scope {
  final Set<String> _used = {};

  String unique(String base) {
    var candidate = base;
    var i = 0;
    while (!_used.add(candidate)) {
      candidate = '${base}_${i++}';
    }
    return candidate;
  }
}

/// One `let` binding in a generated definition.
class _Let {
  final String text;
  final bool inputDependent;
  _Let(this.text, {required this.inputDependent});
}

/// One field of a generated Lean structure.
class _Field {
  final String name;
  final String type;
  final String? initial;
  _Field(this.name, this.type, {this.initial});
}

/// Which ports of a module share each symbolic width parameter.
class _WidthSignature {
  /// One representative input port per width parameter, in order.
  final List<Logic> representatives;

  /// The parameter index of every symbolic-width port.
  final Map<Logic, int> parameterOf;

  _WidthSignature(this.representatives, this.parameterOf);
}

/// Union-find over signals that must share a width, tracking which classes
/// are forced to a concrete width by a use that depends on the width.
class _WidthClasses {
  final Map<Logic, Logic> _parent = Map.identity();
  final Set<Logic> _concrete = Set.identity();
  final Set<Logic> _withInput = Set.identity();

  /// Once frozen, the classes no longer change and may be queried.
  bool frozen = false;

  Logic root(Logic logic) {
    var current = logic;
    while (true) {
      final parent = _parent[current];
      if (parent == null) {
        return current;
      }
      current = parent;
    }
  }

  void unify(Logic a, Logic b) {
    if (frozen) {
      return;
    }
    final ra = root(a);
    final rb = root(b);
    if (identical(ra, rb)) {
      return;
    }
    if (a.width != b.width) {
      _concrete
        ..add(ra)
        ..add(rb);
      return;
    }
    _parent[ra] = rb;
    if (_concrete.remove(ra)) {
      _concrete.add(rb);
    }
  }

  void concretize(Logic logic) {
    if (!frozen) {
      _concrete.add(root(logic));
    }
  }

  /// Fixes the classes; only classes containing one of [inputs] may remain
  /// symbolic, since their width must be inferable from an argument.
  void freeze(Iterable<Logic> inputs) {
    for (final input in inputs) {
      _withInput.add(root(input));
    }
    frozen = true;
  }

  bool isGeneric(Logic logic) {
    if (!frozen) {
      return false;
    }
    final r = root(logic);
    return !_concrete.contains(r) && _withInput.contains(r);
  }
}

/// Builds the Lean source for a single hierarchical module.
class _LeanModuleBuilder {
  final Module module;
  final String Function(Module) typeOf;
  final String selfName;
  final LeanSynthesizer synth;
  final _WidthClasses? classes;

  /// The generated source, available after [analyze].
  late final String source;

  /// Names of symbolic width parameters, in declaration order.
  final List<String> widthParams = [];
  final Map<Logic, String> _widthParamOfRoot = Map.identity();

  final _scope = _Scope();
  final _lets = <_Let>[];

  /// The input ports that each input-dependent name is computed from.
  final _support = <String, Set<String>>{};

  /// The input ports that each output of a submodule's `cycle` is computed
  /// from, by its term; these refine the entry in [_support] for the cycle.
  final _fieldSupport = <String, Set<String>>{};
  final Map<Logic, String> _exprOf = Map.identity();
  final Set<Logic> _inProgress = Set.identity();
  final Map<Logic, String> _inputNames = Map.identity();
  final _stateFields = <_Field>[];
  final _nextState = <String, String>{};
  final _pendingFlops = <FlipFlop>[];
  final _pendingSequentials = <Sequential>[];
  final _flopStateName = <FlipFlop, String>{};
  final Map<Logic, String> _seqStateName = Map.identity();
  final Map<Logic, String> _asyncVisible = Map.identity();
  final Map<Logic, String> _combinationalValues = Map.identity();
  final Set<Logic> _evaluating = Set.identity();
  final _instanceOf = <Module, String>{};
  final _stateElementOf = <String, Object>{};
  final _cycleEmitted = <Module>{};
  final _imports = <String>{};

  /// The contracts by which submodules are replaced.
  final List<LeanContract> contracts;

  /// The submodules replaced, in the order they were met.
  final _opened = <LeanOpening>[];

  /// The parameter that stands for each replaced submodule.
  final _openParameters = <String>[];

  _LeanModuleBuilder(
      this.module, this.typeOf, this.selfName, this.synth, this.classes,
      {this.contracts = const []}) {
    _structureReserved.forEach(_scope.unique);
    _scope.unique('s');
  }

  /// Builds the model of [module], inferring symbolic widths first when
  /// enabled, and records what parents need to know about it.
  // ignore: prefer_constructors_over_static_methods
  static _LeanModuleBuilder analyze(Module module,
      String Function(Module) typeOf, String selfName, LeanSynthesizer synth,
      {List<LeanContract> contracts = const []}) {
    _WidthClasses? classes;
    if (synth.genericWidths) {
      // A first pass discovers how every signal is used; its output is
      // discarded and the definition is rebuilt with the settled classes.
      classes = _WidthClasses();
      _LeanModuleBuilder(module, typeOf, selfName, synth, classes,
              contracts: contracts)
          ._build();
      classes.freeze(module.inputs.values);
    }
    final builder = _LeanModuleBuilder(module, typeOf, selfName, synth, classes,
        contracts: contracts);
    builder.source = builder._build();
    return builder;
  }

  bool get _isSequential => LeanSynthesizer.isSequential(module);

  // ---------------------------------------------------------------------------
  // Symbolic widths
  // ---------------------------------------------------------------------------

  void _unify(Logic a, Logic b) {
    final c = classes;
    if (c == null) {
      return;
    }
    if (a is LogicStructure || b is LogicStructure) {
      c
        ..concretize(a)
        ..concretize(b);
    }
    c.unify(a, b);
  }

  void _concretize(Logic logic) => classes?.concretize(logic);

  /// The width of [logic] as a Lean term: a parameter name or a numeral.
  String _w(Logic logic) => widthParamOf(logic) ?? '${logic.width}';

  /// The symbolic width parameter of [logic], if it has one.
  String? widthParamOf(Logic logic) {
    final c = classes;
    if (c == null || !c.isGeneric(logic)) {
      return null;
    }
    return _widthParamOfRoot[c.root(logic)];
  }

  String get _structParams =>
      widthParams.isEmpty ? '' : ' (${widthParams.join(' ')} : Nat)';

  String get _defParams =>
      widthParams.isEmpty ? '' : ' {${widthParams.join(' ')} : Nat}';

  // ---------------------------------------------------------------------------
  // Two-state and four-state forms
  // ---------------------------------------------------------------------------

  bool get _x => synth.fourState;

  /// The type of a signal whose width is the term [width].
  String _ty(String width) => _x ? 'Rohd.LV $width' : 'BitVec $width';

  /// A known constant [value] of the width given by the term [width].
  String _known(BigInt value, String width) =>
      _x ? '(Rohd.LV.ofBV $value#$width)' : '$value#$width';

  /// The literal for [value], of the width given by the term [width].
  String _literal(LogicValue value, String width) {
    if (value.isValid) {
      return _known(value.toBigInt(), width);
    }
    if (!_x) {
      if (!synth.invalidConstantsAsZero) {
        throw LeanSynthesisException(
            'Constant with X/Z bits ($value) cannot be modeled in a '
            'two-state model; set invalidConstantsAsZero to model it as '
            'zero, or use a four-state model.');
      }
      return _known(BigInt.zero, width);
    }
    final (bits, unknown) = LeanSynthesizer.rails(value);
    return '(Rohd.LV.mk $bits#$width $unknown#$width)';
  }

  /// The value of a signal that nothing assigns.
  String _unassigned(Logic logic) =>
      _x ? '(Rohd.LV.allX ${_w(logic)})' : '0#${_w(logic)}';

  /// The value a register holds before anything is loaded into it.
  String _initial(Logic logic) =>
      _x ? 'Rohd.LV.allX ${_w(logic)}' : '0#${_w(logic)}';

  /// The condition that the one-bit term [condition] is true.
  String _isTrue(String condition) =>
      _x ? 'Rohd.LV.isTrue $condition' : '$condition = 1#1';

  /// The condition that the terms [a] and [b] are identical.
  String _identical(String a, String b) =>
      _x ? 'Rohd.LV.same $a $b' : '$a = $b';

  /// The term that is [whenTrue] if [condition] holds and [whenFalse]
  /// otherwise; both are atomic terms.
  String _select(String condition, String whenTrue, String whenFalse) => _x
      ? 'Rohd.LV.ite ($condition) $whenTrue $whenFalse'
      : 'if $condition then $whenTrue else $whenFalse';

  /// The term for a constant shift [amount] applied to [shifted]. An amount
  /// too large to evaluate a shift by is limited to the width shifted,
  /// which gives the same result.
  String _shiftAmount(BigInt amount, Logic shifted) =>
      amount < BigInt.from(1 << 16)
          ? '$amount'
          : '(min $amount ${_w(shifted)})';

  /// The constant driving [port], if it is driven by one.
  static LogicValue? _constantDriving(Logic port) {
    Logic? source = port;
    final seen = Set<Logic>.identity();
    while (source != null && seen.add(source)) {
      if (source is Const) {
        return source.value;
      }
      source = source.srcConnection;
    }
    return null;
  }

  /// A reference to one of this definition's structures, applied to the
  /// width parameters.
  String _type(String suffix) => widthParams.isEmpty
      ? '$selfName.$suffix'
      : '($selfName.$suffix ${widthParams.join(' ')})';

  // ---------------------------------------------------------------------------
  // Definition assembly
  // ---------------------------------------------------------------------------

  String _build() {
    if (module.inOuts.isNotEmpty) {
      throw LeanSynthesisException(
          'inOut ports are not supported (${module.definitionName}).');
    }
    for (final input in module.inputs.values) {
      final name = _scope.unique(_sanitize(input.name));
      _inputNames[input] = name;
    }
    module.inputs.forEach((port, input) {
      _support[_inputNames[input]!] = {port};
    });
    for (final port in [...module.inputs.values, ...module.outputs.values]) {
      if (port is LogicStructure) {
        _concretize(port);
      }
    }
    final c = classes;
    if (c != null && c.frozen) {
      for (final input in module.inputs.values) {
        if (c.isGeneric(input) &&
            !_widthParamOfRoot.containsKey(c.root(input))) {
          final name = _scope.unique('w_${_sanitize(input.name)}');
          _widthParamOfRoot[c.root(input)] = name;
          widthParams.add(name);
        }
      }
    }

    final outputExprs = <String, String>{};
    for (final entry in module.outputs.entries) {
      outputExprs[_sanitize(entry.key)] = _expr(entry.value);
    }

    final mooreOutputs = {
      for (final e in module.outputs.entries)
        if (!_dependsOnInputs(outputExprs[_sanitize(e.key)]!)) e.key
    };
    synth._mooreOutputs[module] = mooreOutputs;
    synth._outputSupport[module] = {
      for (final e in module.outputs.entries)
        e.key: _supportOf(outputExprs[_sanitize(e.key)]!)
    };
    synth._stateElements[module] = _stateElementOf;

    // State elements are resolved after the outputs so that reading state
    // never requires evaluating the logic that updates it.
    while (_pendingFlops.isNotEmpty ||
        _pendingSequentials.isNotEmpty ||
        _instanceOf.keys.any(_needsCycle)) {
      if (_pendingFlops.isNotEmpty) {
        final flop = _pendingFlops.removeAt(0);
        _nextState[_flopStateName[flop]!] = _flopNext(flop);
      } else if (_pendingSequentials.isNotEmpty) {
        _execSequential(_pendingSequentials.removeAt(0));
      } else {
        _emitCycle(_instanceOf.keys.firstWhere(_needsCycle));
      }
    }

    if (c != null && c.frozen) {
      final parameterOf = Map<Logic, int>.identity();
      final representatives = <Logic>[];
      for (final port in [...module.inputs.values, ...module.outputs.values]) {
        final name = widthParamOf(port);
        if (name != null) {
          final index = widthParams.indexOf(name);
          parameterOf[port] = index;
        }
      }
      for (final name in widthParams) {
        representatives.add(module.inputs.values
            .firstWhere((input) => widthParamOf(input) == name));
      }
      synth._signatures[module] = _WidthSignature(representatives, parameterOf);
    }

    const core = LeanSynthesizer.coreModule;
    final buf = StringBuffer()
      ..writeln('-- Generated by the ROHD LeanSynthesizer. Do not edit.')
      ..writeln('import ${_x ? LeanSynthesizer.fourStateModule : core}');
    for (final imp in {
      ..._imports,
      for (final opening in _opened) ...opening.contract.imports
    }.toList()
      ..sort()) {
      buf.writeln('import $imp');
    }
    buf
      ..writeln()
      ..writeln('set_option maxRecDepth 4096')
      ..writeln('set_option linter.unusedVariables false')
      ..writeln()
      ..writeln('namespace ${synth.generatedNamespace}')
      ..writeln();

    _writeStructure(buf, 'Out', [
      for (final e in module.outputs.entries)
        _Field(_sanitize(e.key), _ty(_w(e.value)))
    ]);

    final params = [
      for (final input in module.inputs.values)
        ' (${_inputNames[input]} : ${_ty(_w(input))})'
    ].join();
    final paramNames =
        module.inputs.values.map((i) => ' ${_inputNames[i]!}').join();
    final outLiteral = _structLiteral(outputExprs);

    if (!_isSequential && _opened.isNotEmpty) {
      // What each replaced submodule gives, and the definition as a
      // function of them.
      final taken = StringBuffer();
      final given = StringBuffer();
      // One structure for all that give the same outputs, and nothing
      // derived for it: it is only taken apart.
      final structures = <String, String>{};
      for (final (index, opening) in _opened.indexed) {
        final fields = [
          for (final port in opening.module.outputs.entries)
            '  ${_sanitize(port.key)} : ${_ty(_w(port.value))}\n'
        ].join();
        final structure = structures.putIfAbsent(fields, () {
          final name = '$selfName.Child${structures.length}';
          buf
            ..writeln('structure $name where')
            ..writeln(fields);
          return name;
        });
        final type = [...opening.inputs.map((input) => input.type), structure]
            .join(' → ');
        taken.write(' (${_openParameters[index]} : $type)');
        final says = _structLiteral(opening.outputs);
        given.write(opening.inputs.isEmpty
            ? ' $says'
            : ' (fun ${opening.inputs.map((i) => i.name).join(' ')} => '
                '$says)');
      }
      buf.writeln('def $selfName.open$taken$params : ${_type('Out')} :=');
      for (final l in _lets) {
        buf.writeln('  ${l.text}');
      }
      buf
        ..writeln('  $outLiteral')
        ..writeln();
      final opens = {for (final opening in _opened) ...opening.contract.opens};
      if (opens.isNotEmpty) {
        buf.writeln('open ${opens.join(' ')} in');
      }
      buf
        ..writeln('def $selfName$params : ${_type('Out')} :=')
        ..writeln('  $selfName.open$given$paramNames')
        ..writeln();
    } else if (!_isSequential) {
      buf.writeln('def $selfName$_defParams$params : ${_type('Out')} :=');
      for (final l in _lets) {
        buf.writeln('  ${l.text}');
      }
      buf
        ..writeln('  $outLiteral')
        ..writeln();
    } else {
      final stateParam = '$_defParams (s : ${_type('State')})';
      _writeStructure(buf, 'State', _stateFields);
      _writeStructure(buf, 'In', [
        for (final input in module.inputs.values)
          _Field(_inputNames[input]!, _ty(_w(input)))
      ]);
      _writeStructure(buf, 'Cycle', [
        _Field('out', _type('Out')),
        _Field('next', _type('State')),
      ]);
      buf.writeln('def $selfName.cycle$stateParam$params'
          ' : ${_type('Cycle')} :=');
      for (final l in _lets) {
        buf.writeln('  ${l.text}');
      }
      buf
        ..writeln('  { out := $outLiteral,'
            ' next := ${_structLiteral(_nextState)} }')
        ..writeln();
      _writeStructure(buf, 'Moore', [
        for (final e in module.outputs.entries)
          if (mooreOutputs.contains(e.key))
            _Field(_sanitize(e.key), _ty(_w(e.value)))
      ]);
      buf
        ..writeln('/-- Outputs that depend only on the state (Moore outputs);'
            ' agrees with `cycle` for any inputs. -/')
        ..writeln('def $selfName.moore$stateParam : ${_type('Moore')} :=');
      for (final l in _lets.where((l) => !l.inputDependent)) {
        buf.writeln('  ${l.text}');
      }
      buf
        ..writeln('  ${_structLiteral({
              for (final e in module.outputs.entries)
                if (mooreOutputs.contains(e.key))
                  _sanitize(e.key): outputExprs[_sanitize(e.key)]!
            })}')
        ..writeln()
        ..writeln('def $selfName.out$stateParam$params : ${_type('Out')} :=')
        ..writeln('  ($selfName.cycle s$paramNames).out')
        ..writeln()
        ..writeln('def $selfName.step$stateParam$params : ${_type('State')} :=')
        ..writeln('  ($selfName.cycle s$paramNames).next')
        ..writeln()
        ..writeln('/-- An arbitrary (all-zero) starting state. -/')
        ..writeln('def $selfName.init$_defParams : ${_type('State')} :=')
        ..writeln('  ${_structLiteral({
              for (final f in _stateFields) f.name: f.initial!
            })}')
        ..writeln()
        ..writeln('def $selfName.cycleIn$stateParam'
            ' (i : ${_type('In')}) : ${_type('Cycle')} :=')
        ..writeln('  $selfName.cycle s'
            '${module.inputs.values.map((x) => ' i.${_inputNames[x]}').join()}')
        ..writeln()
        ..writeln('def $selfName.stepIn$stateParam'
            ' (i : ${_type('In')}) : ${_type('State')} :=')
        ..writeln('  ($selfName.cycleIn s i).next')
        ..writeln()
        ..writeln('/-- Outputs produced in each cycle while consuming the'
            ' inputs, starting from `s`. -/')
        ..writeln('def $selfName.run$stateParam :'
            ' List ${_type('In')} → List ${_type('Out')}')
        ..writeln('  | [] => []')
        ..writeln('  | i :: rest =>')
        ..writeln('    let c := $selfName.cycleIn s i')
        ..writeln('    c.out :: $selfName.run c.next rest')
        ..writeln()
        ..writeln('/-- The state reached after consuming the inputs from'
            ' `s`. -/')
        ..writeln('def $selfName.runState$stateParam'
            ' (inputs : List ${_type('In')}) : ${_type('State')} :=')
        ..writeln('  inputs.foldl $selfName.stepIn s')
        ..writeln();
    }

    buf.writeln('end ${synth.generatedNamespace}');
    return buf.toString();
  }

  void _writeStructure(StringBuffer buf, String suffix, List<_Field> fields) {
    // Lean generates extensionality lemmas and decidable equality in time
    // that grows faster than the square of the number of fields: seconds
    // for the 64 outputs of a prefix tree, which no proof uses.
    final small = fields.length <= LeanSynthesizer.maxExtensionalFields;
    buf.writeln('${small ? '@[ext] ' : ''}'
        'structure $selfName.$suffix$_structParams where');
    for (final f in fields) {
      buf.writeln('  ${f.name} : ${f.type}');
    }
    buf
      ..writeln('  deriving Repr${small ? ', DecidableEq' : ''}')
      ..writeln();
  }

  static String _structLiteral(Map<String, String> fields) {
    if (fields.isEmpty) {
      return '{}';
    }
    return '{ ${fields.entries.map((e) => '${e.key} := ${e.value}').join(', ')}'
        ' }';
  }

  // ---------------------------------------------------------------------------
  // Expression construction
  // ---------------------------------------------------------------------------

  /// Binds [expr] to a fresh `let` named after [hint] unless it is atomic.
  String _bind(String hint, String expr) {
    if (_isAtom(expr)) {
      return expr;
    }
    final name = _scope.unique(_sanitize(hint));
    final dependent = _dependsOnInputs(expr);
    _lets.add(_Let('let $name := $expr', inputDependent: dependent));
    if (dependent) {
      _support[name] = _supportOf(expr);
    }
    return name;
  }

  static final RegExp _identifier = RegExp('[A-Za-z_][A-Za-z0-9_.]*');

  /// Whether [expr] (over atoms) depends on the current-cycle inputs.
  bool _dependsOnInputs(String expr) =>
      _identifier.allMatches(expr).map((m) => m[0]!).any((t) =>
          _support.containsKey(t) || _support.containsKey(t.split('.').first));

  /// The input ports that [expr] (over atoms) is computed from.
  Set<String> _supportOf(String expr) => {
        for (final match in _identifier.allMatches(expr))
          ...?(_fieldSupport[match[0]!] ??
              _support[match[0]!] ??
              _support[match[0]!.split('.').first])
      };

  static bool _isAtom(String expr) =>
      RegExp(r'^[A-Za-z_][A-Za-z0-9_.]*$').hasMatch(expr) ||
      RegExp(r'^[0-9]+#[A-Za-z0-9_]+$').hasMatch(expr);

  /// Returns a Lean term (always atomic) for [logic] in the current module.
  String _expr(Logic logic) {
    final memo = _exprOf[logic];
    if (memo != null) {
      return memo;
    }
    if (!_inProgress.add(logic)) {
      throw LeanSynthesisException('Combinational loop through ${logic.name}'
          ' in ${module.definitionName}.');
    }
    final result = _bind(logic.name, _compute(logic));
    _inProgress.remove(logic);
    _exprOf[logic] = result;
    return result;
  }

  String _compute(Logic logic) {
    if (logic.width == 0) {
      throw LeanSynthesisException('Zero-width signal ${logic.name}.');
    }
    if (logic is Const) {
      return _constant(logic);
    }
    if (logic is LogicNet) {
      throw LeanSynthesisException('LogicNet ${logic.name} is not supported.');
    }
    final inputName = _inputNames[logic];
    if (inputName != null) {
      return inputName;
    }
    final fromPort = _sliceOfInputPort(logic);
    if (fromPort != null) {
      return fromPort;
    }
    final owner = logic.parentModule;
    if (owner != null && owner != module) {
      if (owner.parent == module) {
        return _subOutput(owner, logic);
      }
      throw LeanSynthesisException(
          'Signal ${logic.name} (owned by ${owner.definitionName}) is '
          'referenced from outside its hierarchy in '
          '${module.definitionName}.');
    }
    final src = logic.srcConnection;
    if (src != null) {
      _unify(logic, src);
      return _expr(src);
    }
    if (logic is LogicStructure) {
      _concretize(logic);
      logic.elements.forEach(_concretize);
      return _concat(logic.elements.map(_expr).toList().reversed);
    }
    throw LeanSynthesisException(
        'Signal ${logic.name} in ${module.definitionName} has no driver.');
  }

  /// If [logic] lies within an input port structure of this module, the
  /// slice of that port it occupies; otherwise `null`.
  String? _sliceOfInputPort(Logic logic) {
    var offset = 0;
    var child = logic;
    var ancestor = logic.parentStructure;
    while (ancestor != null) {
      offset += _offsetWithin(ancestor, child);
      if (_inputNames.containsKey(ancestor)) {
        _concretize(logic);
        return _extract(_expr(ancestor), offset, logic.width);
      }
      child = ancestor;
      ancestor = ancestor.parentStructure;
    }
    return null;
  }

  static int _offsetWithin(LogicStructure parent, Logic child) {
    var offset = 0;
    for (final element in parent.elements) {
      if (identical(element, child)) {
        return offset;
      }
      offset += element.width;
    }
    throw LeanSynthesisException(
        '${child.name} is not an element of ${parent.name}.');
  }

  /// The term for the value driven into a submodule input [port].
  String _arg(Logic port) {
    final src = port.srcConnection;
    if (src != null) {
      _unify(port, src);
      return _expr(src);
    }
    if (port is LogicStructure) {
      _concretize(port);
      port.elements.forEach(_concretize);
      return _bind(
          port.name, _concat(port.elements.map(_arg).toList().reversed));
    }
    throw LeanSynthesisException('Input ${port.name} of'
        ' ${port.parentModule?.definitionName} is undriven.');
  }

  String _concat(Iterable<String> msbFirst) {
    final parts = msbFirst.toList();
    if (parts.length == 1) {
      return parts.single;
    }
    if (_x) {
      String atomic(String term) => _isAtom(term) ? term : '($term)';
      return parts.skip(1).fold(parts.first,
          (all, part) => 'Rohd.LV.append ${atomic(all)} ${atomic(part)}');
    }
    return parts.join(' ++ ');
  }

  String _extract(String atom, int offset, int width) => _x
      ? 'Rohd.LV.extract $offset $width $atom'
      : "BitVec.extractLsb' $offset $width $atom";

  /// The literal for constant signal [logic]; a zero constant keeps the
  /// (possibly symbolic) width of whatever it drives.
  String _constant(Const logic) => _literal(logic.value, _w(logic));

  // ---------------------------------------------------------------------------
  // Submodules
  // ---------------------------------------------------------------------------

  /// A term for output signal [out] (a port or a leaf of a port) of [sub].
  String _subOutput(Module sub, Logic out) {
    final port = _portContaining(sub, out);
    final portExpr = _exprOf[port] ?? _computePort(sub, port);
    if (identical(port, out)) {
      return portExpr;
    }
    var offset = 0;
    var child = out;
    var ancestor = out.parentStructure;
    while (ancestor != null && !identical(ancestor, port)) {
      offset += _offsetWithin(ancestor, child);
      child = ancestor;
      ancestor = ancestor.parentStructure;
    }
    offset += _offsetWithin(port as LogicStructure, child);
    _concretize(port);
    _concretize(out);
    return _extract(portExpr, offset, out.width);
  }

  static Logic _portContaining(Module sub, Logic leaf) {
    var current = leaf;
    while (!sub.outputs.values.any((o) => identical(o, current))) {
      final parent = current.parentStructure;
      if (parent == null) {
        throw LeanSynthesisException(
            '${leaf.name} is not an output of ${sub.definitionName}.');
      }
      current = parent;
    }
    return current;
  }

  String _computePort(Module sub, Logic port) {
    String result;
    if (sub is Combinational || sub is Sequential) {
      result = _alwaysOutput(sub, port);
    } else if (sub is FlipFlop && sub.q is! LogicStructure) {
      result = _flopState(sub);
    } else if (LeanSynthesizer.isInlinedPrimitive(sub)) {
      result = _bind(port.name, _primitive(sub, port));
    } else {
      final inst = _instantiate(sub);
      final portName = _portName(sub, port);
      final field = _sanitize(portName);
      if (!LeanSynthesizer.isSequential(sub)) {
        result = '$inst.$field';
      } else if (_mooreOutputsOf(sub).contains(portName)) {
        result = '${inst}_m.$field';
      } else if (!_cycleEmitted.contains(sub) &&
          (_cycleInProgress.contains(sub) || _feedsBack(sub, port))) {
        result = _outputFromItsInputs(sub, port);
      } else {
        _emitCycle(sub);
        result = '$inst.out.$field';
      }
    }
    _exprOf[port] = result;
    return result;
  }

  /// Ensures the per-module facts a parent needs about [sub] exist.
  void _ensureAnalyzed(Module sub) {
    if (synth._mooreOutputs[sub] == null ||
        (synth.genericWidths && synth._signatures[sub] == null)) {
      analyze(sub, typeOf, 'Probe', synth);
    }
  }

  Set<String> _mooreOutputsOf(Module sub) {
    _ensureAnalyzed(sub);
    return synth._mooreOutputs[sub]!;
  }

  Map<String, Set<String>> _outputSupportOf(Module sub) {
    _ensureAnalyzed(sub);
    return synth._outputSupport[sub]!;
  }

  static String _portName(Module sub, Logic port) =>
      sub.outputs.entries.firstWhere((e) => identical(e.value, port)).key;

  /// Relates the widths of [sub]'s ports as its own definition does, and
  /// returns the explicit width arguments for references to its structures.
  String _applySignature(Module sub) {
    if (classes == null) {
      return '';
    }
    _ensureAnalyzed(sub);
    final signature = synth._signatures[sub]!;
    for (final port in [...sub.inputs.values, ...sub.outputs.values]) {
      final index = signature.parameterOf[port];
      if (index == null) {
        _concretize(port);
      } else {
        _unify(port, signature.representatives[index]);
      }
    }
    return signature.representatives.map((r) => ' ${_w(r)}').join();
  }

  String _instantiate(Module sub) {
    final existing = _instanceOf[sub];
    if (existing != null) {
      return existing;
    }
    for (final contract in contracts) {
      if (contract.appliesTo(sub)) {
        return _open(sub, contract);
      }
    }
    final type = typeOf(sub);
    _imports.add('${synth.generatedModulePrefix}.$type');
    final name = _scope.unique(_sanitize(sub.uniqueInstanceName));
    _instanceOf[sub] = name;
    final typeArgs = _applySignature(sub);
    if (LeanSynthesizer.isSequential(sub)) {
      _scope.unique('${name}_m');
      _stateElementOf[name] = sub;
      _stateFields
          .add(_Field(name, '$type.State$typeArgs', initial: '$type.init'));
      _lets.add(
          _Let('let ${name}_m := $type.moore s.$name', inputDependent: false));
      _nextState[name] = '$name.next';
    } else {
      final args = sub.inputs.values.map(_arg).map((a) => ' $a').join();
      final dependent = _dependsOnInputs(args);
      _lets.add(_Let('let $name := $type$args', inputDependent: dependent));
      if (dependent) {
        _support[name] = _supportOf(args);
      }
    }
    return name;
  }

  /// Puts in place of [sub] a function that the definition takes, and
  /// notes what [contract] says of it.
  ///
  /// The names here are of the place and not of [sub], so that the
  /// definition is the same whichever module is put there.
  String _open(Module sub, LeanContract contract) {
    if (_x || classes != null) {
      throw LeanSynthesisException(
          'A contract cannot yet stand for a submodule in a four-state '
          'model or one with symbolic widths (${module.definitionName}).');
    }
    if (LeanSynthesizer.isSequential(sub) || _isSequential) {
      throw LeanSynthesisException(
          'A contract cannot yet stand for a submodule where there is '
          'state: ${sub.definitionName} in ${module.definitionName}.');
    }
    final inputs = [
      for (final input in sub.inputs.values)
        (name: _sanitize(input.name), type: _ty(_w(input)))
    ];
    if (inputs.map((input) => input.name).toSet().length != inputs.length) {
      throw LeanSynthesisException(
          'Two inputs of ${sub.definitionName} have one name in Lean.');
    }
    final terms = contract.outputs(sub);
    final missing = sub.outputs.keys.where((port) => !terms.containsKey(port));
    if (missing.isNotEmpty) {
      throw LeanSynthesisException(
          'The contract ${contract.name} does not say what '
          '${missing.join(', ')} of ${sub.definitionName} is.');
    }
    final index = _opened.length;
    final name = _scope.unique('opened$index');
    _openParameters.add(_scope.unique('child$index'));
    _opened.add((
      module: sub,
      contract: contract,
      inputs: inputs,
      outputs: {
        for (final port in sub.outputs.keys) _sanitize(port): terms[port]!
      },
    ));
    _instanceOf[sub] = name;
    final args = sub.inputs.values.map(_arg).map((a) => ' $a').join();
    final dependent = _dependsOnInputs(args);
    _lets.add(_Let('let $name := ${_openParameters[index]}$args',
        inputDependent: dependent));
    if (dependent) {
      _support[name] = _supportOf(args);
    }
    return name;
  }

  bool _needsCycle(Module sub) =>
      LeanSynthesizer.isSequential(sub) && !_cycleEmitted.contains(sub);

  /// Emits the `cycle` evaluation of sequential child [sub], which requires
  /// its current-cycle inputs; used for Mealy outputs and the next state.
  void _emitCycle(Module sub) {
    if (_cycleEmitted.contains(sub) || !_cycleInProgress.add(sub)) {
      return;
    }
    final name = _instanceOf[sub]!;
    final type = typeOf(sub);
    final args = {
      for (final input in sub.inputs.entries) input.key: _arg(input.value)
    };
    _cycleInProgress.remove(sub);
    _cycleEmitted.add(sub);
    final applied = args.values.map((a) => ' $a').join();
    _lets.add(
        _Let('let $name := $type.cycle s.$name$applied', inputDependent: true));
    _support[name] = _supportOf(args.values.join(' '));
    _outputSupportOf(sub).forEach((output, inputs) {
      _fieldSupport['$name.out.${_sanitize(output)}'] =
          _supportOf(inputs.map((input) => args[input]!).join(' '));
    });
  }

  /// Submodules whose `cycle` arguments are being computed.
  final _cycleInProgress = <Module>{};

  /// A term for Mealy output [port] of sequential child [sub] that is
  /// computed from only the inputs it depends on, so that the child's other
  /// inputs may themselves depend on it. The inputs it does not depend on
  /// are replaced by zero, which cannot change its value.
  String _outputFromItsInputs(Module sub, Logic port) {
    final name = _instantiate(sub);
    final portName = _portName(sub, port);
    final support = _outputSupportOf(sub)[portName]!;
    final args = [
      for (final input in sub.inputs.entries)
        if (support.contains(input.key))
          _arg(input.value)
        else
          _known(BigInt.zero, _w(input.value))
    ];
    final applied = args.map((a) => ' $a').join();
    return _bind('${name}_$portName',
        '(${typeOf(sub)}.cycle s.$name$applied).out.${_sanitize(portName)}');
  }

  /// Whether an input of [sub] that its output [port] does not depend on is
  /// itself computed from [port], which evaluating the whole `cycle` to
  /// obtain [port] would mistake for a combinational loop.
  bool _feedsBack(Module sub, Logic port) {
    final support = _outputSupportOf(sub)[_portName(sub, port)]!;
    final visited = Set<Logic>.identity();
    return sub.inputs.entries.any((input) =>
        !support.contains(input.key) &&
        _derivesFrom(input.value, port, visited));
  }

  /// Whether [logic] is computed, within a cycle, from submodule output
  /// [target]. Errs toward `true`.
  bool _derivesFrom(Logic logic, Logic target, Set<Logic> visited) {
    if (identical(logic, target)) {
      return true;
    }
    if (!visited.add(logic) ||
        logic is Const ||
        _inputNames.containsKey(logic)) {
      return false;
    }
    bool any(Iterable<Logic> sources) =>
        sources.any((source) => _derivesFrom(source, target, visited));
    final owner = logic.parentModule;
    final ofSubmodule = owner != null && owner != module;
    if (ofSubmodule && !_isWithin(logic, owner.inputs.values)) {
      // An output of a submodule, or a signal within one.
      if (!_isWithin(logic, owner.outputs.values)) {
        return any(owner.inputs.values);
      }
      final port = _portContaining(owner, logic);
      if (identical(port, target)) {
        return true;
      }
      if (owner is FlipFlop || owner is Sequential) {
        // Registered, apart from the effect of an asynchronous reset.
        final asynchronous = owner is FlipFlop
            ? owner.asyncReset
            : (owner as Sequential).asyncReset;
        return asynchronous && any(owner.inputs.values);
      }
      if (LeanSynthesizer.isInlinedPrimitive(owner) ||
          !LeanSynthesizer.isSequential(owner)) {
        return any(owner.inputs.values);
      }
      final support = _outputSupportOf(owner)[_portName(owner, port)]!;
      return any([
        for (final input in owner.inputs.entries)
          if (support.contains(input.key)) input.value
      ]);
    }
    final source = logic.srcConnection;
    if (source != null) {
      return _derivesFrom(source, target, visited);
    }
    final parent = logic.parentStructure;
    return (logic is LogicStructure && any(logic.elements)) ||
        (parent != null && _derivesFrom(parent, target, visited));
  }

  /// Whether [logic] is one of [ports] or lies within one of them.
  static bool _isWithin(Logic logic, Iterable<Logic> ports) {
    for (Logic? current = logic;
        current != null;
        current = current.parentStructure) {
      if (ports.any((port) => identical(port, current))) {
        return true;
      }
    }
    return false;
  }

  // ---------------------------------------------------------------------------
  // Flip-flops
  // ---------------------------------------------------------------------------

  String _flopState(FlipFlop flop) {
    final existing = _flopStateName[flop];
    if (existing != null) {
      return 's.$existing';
    }
    final q = flop.q;
    final dst =
        q.dstConnections.where((d) => d.parentModule == module).firstOrNull;
    final name = _scope.unique(_sanitize(dst?.name ?? flop.name));
    _flopStateName[flop] = name;
    _stateElementOf[name] = q;
    _stateFields.add(_Field(name, _ty(_w(q)), initial: _initial(q)));
    _pendingFlops.add(flop);
    final reset = _namedInput(flop, 'reset');
    if (!flop.asyncReset || reset == null) {
      return 's.$name';
    }
    // An asynchronous reset takes effect as soon as it is asserted, so the
    // value seen during the cycle already reflects it.
    if (_namedInput(flop, 'resetValue') != null) {
      throw LeanSynthesisException('Flip-flop ${flop.name} in '
          '${module.definitionName} has an asynchronous reset to a '
          'non-constant value, which is not supported.');
    }
    return _bind(name,
        _select(_isTrue(_control(reset)), _flopResetValue(flop), 's.$name'));
  }

  /// The constant reset value of [flop], which has a reset and no reset
  /// value port.
  String _flopResetValue(FlipFlop flop) {
    final constant = flop.constantResetValue;
    return constant == null
        ? _known(BigInt.zero, _w(flop.q))
        : _literal(constant, _w(flop.q));
  }

  Logic? _namedInput(Module m, String base) {
    for (final e in m.inputs.entries) {
      final stripped = e.key.replaceFirst(RegExp('^_+'), '');
      if (stripped == base || stripped.startsWith('${base}_')) {
        return e.value;
      }
    }
    return null;
  }

  Logic _requiredInput(Module m, String base) =>
      _namedInput(m, base) ??
      (throw LeanSynthesisException(
          'Could not find input "$base" on ${m.runtimeType}.'));

  /// The term for one-bit control input [port], which is always concrete.
  String _control(Logic port) {
    _concretize(port);
    return _arg(port);
  }

  String _flopNext(FlipFlop flop) {
    final clk = _namedInput(flop, 'clk');
    if (clk != null) {
      _control(clk);
    }
    final dPort = _requiredInput(flop, 'd');
    _unify(dPort, flop.q);
    final d = _arg(dPort);
    final current = 's.${_flopStateName[flop]!}';
    var next = d;
    final en = _namedInput(flop, 'en');
    if (en != null) {
      next = _bind(
          '${flop.name}_en', _select(_isTrue(_control(en)), next, current));
    }
    final reset = _namedInput(flop, 'reset');
    if (reset != null) {
      final resetValuePort = _namedInput(flop, 'resetValue');
      String resetValue;
      if (resetValuePort != null) {
        _unify(resetValuePort, flop.q);
        resetValue = _arg(resetValuePort);
      } else {
        resetValue = _flopResetValue(flop);
      }
      next = _bind('${flop.name}_rst',
          _select(_isTrue(_control(reset)), resetValue, next));
    }
    return next;
  }

  // ---------------------------------------------------------------------------
  // Always blocks (Combinational / Sequential)
  // ---------------------------------------------------------------------------

  /// The conditionals of a [Combinational] or [Sequential] block.
  static List<Conditional> _conditionalsOf(Module always) =>
      always is Combinational
          ? always.conditionals
          : (always as Sequential).conditionals;

  /// Receiver leaves (enclosing-module scope) of an always block.
  static List<Logic> _receiverLeaves(Module always) {
    final leaves = <Logic>[];
    for (final c in _conditionalsOf(always)) {
      for (final r in c.receivers) {
        for (final leaf in _leaves(r)) {
          if (!leaves.any((l) => identical(l, leaf))) {
            leaves.add(leaf);
          }
        }
      }
    }
    return leaves;
  }

  static List<Logic> _leaves(Logic logic) =>
      logic is LogicStructure ? logic.leafElements : [logic];

  String _alwaysOutput(Module always, Logic port) {
    final portLeaves = _leaves(port);
    if (portLeaves.length > 1) {
      _concretize(port);
    }
    final leaves = <String>[];
    for (final portLeaf in portLeaves) {
      final receiverLeaf = portLeaf.dstConnections
          .where((d) => d.parentModule == module)
          .firstOrNull;
      if (receiverLeaf == null) {
        throw LeanSynthesisException(
            'Output ${port.name} of ${always.name} drives nothing.');
      }
      if (portLeaves.length > 1) {
        _concretize(receiverLeaf);
      } else {
        _unify(port, receiverLeaf);
      }
      leaves.add(always is Sequential
          ? _sequentialState(always, receiverLeaf)
          : _combinationalValue(always as Combinational, receiverLeaf));
    }
    return _bind(port.name, _concat(leaves.reversed));
  }

  /// The value [receiver] takes from [always].
  ///
  /// Each receiver is evaluated on demand by slicing the block for it alone.
  /// A driver may therefore read another receiver of the same block (as the
  /// static single-assignment form does); it sees that receiver's final
  /// value, which is what a legal block, never writing a signal after
  /// reading it, produces.
  String _combinationalValue(Combinational always, Logic receiver) {
    final known = _combinationalValues[receiver];
    if (known != null) {
      return known;
    }
    if (!_evaluating.add(receiver)) {
      throw LeanSynthesisException('Combinational loop through '
          '${receiver.name} in ${module.definitionName}.');
    }
    final value =
        _slice(always.conditionals, receiver, null) ?? _unassigned(receiver);
    _evaluating.remove(receiver);
    return _combinationalValues[receiver] = value;
  }

  /// The current-state term of [receiver], allocating state for every
  /// receiver of [always] and queueing its next-state computation on first
  /// use.
  String _sequentialState(Sequential always, Logic receiver) {
    if (!_seqStateName.containsKey(receiver)) {
      if (always.triggerEdges.length > (always.asyncReset ? 2 : 1)) {
        throw LeanSynthesisException(
            'Multiple clocks in ${always.name} are not supported.');
      }
      // Clocks and other triggers are one-bit controls, not payloads.
      for (final edge in always.triggerEdges) {
        final trigger = always.inputs[edge.portName];
        if (trigger != null) {
          _control(trigger);
        }
      }
      for (final r in _receiverLeaves(always)) {
        final name = _scope.unique(_sanitize(r.name));
        _seqStateName[r] = name;
        _stateElementOf[name] = r;
        _stateFields.add(_Field(name, _ty(_w(r)), initial: _initial(r)));
      }
      _pendingSequentials.add(always);
    }
    final state = 's.${_seqStateName[receiver]!}';
    if (!always.asyncReset || always.triggerEdges.length < 2) {
      return state;
    }
    return _asyncVisible[receiver] ??=
        _asynchronouslyReset(always, receiver, state);
  }

  /// The value of [receiver] seen during a cycle, given its registered value
  /// [state]: an asynchronous reset takes effect as soon as it is asserted.
  String _asynchronouslyReset(Sequential always, Logic receiver, String state) {
    // ROHD wraps the block as `If(reset, then: resets, orElse: contents)`.
    final wrapped =
        always.conditionals.length == 1 ? always.conditionals.single : null;
    if (wrapped is! If || wrapped.iffs.isEmpty) {
      throw LeanSynthesisException('The asynchronous reset of ${always.name} '
          'in ${module.definitionName} has an unsupported form.');
    }
    final resetBranch = wrapped.iffs.first;
    final drivers = <Logic>[];
    void collect(List<Conditional> conditionals) {
      for (final conditional in conditionals) {
        if (conditional is ConditionalGroup) {
          collect(conditional.conditionals);
        } else if (conditional is ConditionalAssign) {
          if (_assigns(conditional, receiver)) {
            drivers.add(conditional.driver);
          }
        } else {
          throw LeanSynthesisException('The asynchronous reset of '
              '${always.name} in ${module.definitionName} has an unsupported '
              'form.');
        }
      }
    }

    collect(resetBranch.then);
    if (drivers.isEmpty) {
      return state;
    }
    if (!drivers.every(_isConstantDriven)) {
      throw LeanSynthesisException('${receiver.name} in '
          '${module.definitionName} has an asynchronous reset to a '
          'non-constant value, which is not supported.');
    }
    final resetValue = _slice(resetBranch.then, receiver, null)!;
    return _bind(receiver.name,
        _select(_condition(resetBranch.condition), resetValue, state));
  }

  /// Whether [logic] is computed from constants alone.
  bool _isConstantDriven(Logic logic, [Set<Logic>? visited]) {
    final seen = visited ?? Set.identity();
    if (!seen.add(logic)) {
      return false;
    }
    if (logic is Const) {
      return true;
    }
    final owner = logic.parentModule;
    final isChildOutput = owner != null &&
        owner != module &&
        !owner.inputs.values.any((input) => identical(input, logic));
    if (isChildOutput) {
      return LeanSynthesizer.isInlinedPrimitive(owner) &&
          !LeanSynthesizer.isSequential(owner) &&
          owner is! Combinational &&
          owner.inputs.values.every((i) => _isConstantDriven(i, seen));
    }
    final source = logic.srcConnection;
    if (source != null) {
      return _isConstantDriven(source, seen);
    }
    return logic is LogicStructure &&
        logic.elements.every((e) => _isConstantDriven(e, seen));
  }

  /// Computes the next state of every receiver of [always]. Every driver and
  /// condition reads values from before the clock edge.
  void _execSequential(Sequential always) {
    for (final r in _receiverLeaves(always)) {
      final current = 's.${_seqStateName[r]!}';
      _nextState[_seqStateName[r]!] =
          _slice(always.conditionals, r, current) ?? current;
    }
  }

  /// Whether [conditional] can assign [target].
  static bool _assigns(Conditional conditional, Logic target) =>
      conditional.receivers
          .any((r) => _leaves(r).any((leaf) => identical(leaf, target)));

  /// The term for [target] after executing [conditionals] in order, given
  /// its term [current] beforehand (`null` when not yet assigned).
  String? _slice(
      List<Conditional> conditionals, Logic target, String? current) {
    var value = current;
    for (final conditional in conditionals) {
      if (_assigns(conditional, target)) {
        value = _sliceOne(conditional, target, value);
      }
    }
    return value;
  }

  String? _sliceOne(Conditional c, Logic target, String? current) {
    if (c is ConditionalAssign) {
      final receiver = c.receiver;
      if (receiver is! LogicStructure) {
        _unify(receiver, c.driver);
        return _expr(c.driver);
      }
      _concretize(receiver);
      _concretize(c.driver);
      var offset = 0;
      for (final leaf in receiver.leafElements) {
        if (identical(leaf, target)) {
          _concretize(leaf);
          return _bind(
              leaf.name, _extract(_expr(c.driver), offset, leaf.width));
        }
        offset += leaf.width;
      }
      return current;
    }
    if (c is ConditionalGroup) {
      return _slice(c.conditionals, target, current);
    }
    if (c is If) {
      var result = current;
      for (final iff in c.iffs.reversed) {
        final thenValue = _slice(iff.then, target, current);
        result = iff is Else
            ? thenValue
            : _choose(
                () => _condition(iff.condition), thenValue, result, target);
      }
      return result;
    }
    if (c is Case) {
      var result = c.defaultItem != null
          ? _slice(c.defaultItem!, target, current)
          : current;
      for (final item in c.items.reversed) {
        final thenValue = _slice(item.then, target, current);
        result = _choose(() {
          _concretize(c.expression);
          _concretize(item.value);
          final subject = _expr(c.expression);
          return c is CaseZ
              ? _caseZCondition(subject, item.value)
              : _identical(subject, _expr(item.value));
        }, thenValue, result, target);
      }
      return result;
    }
    throw LeanSynthesisException('Unsupported conditional ${c.runtimeType} in '
        '${module.definitionName}.');
  }

  /// The term for a one-bit condition signal.
  String _condition(Logic condition) {
    _concretize(condition);
    return _isTrue(_expr(condition));
  }

  /// Selects between two values of [target]; an unassigned side is zero.
  /// The [condition] is only built when the sides differ.
  String? _choose(String Function() condition, String? whenTrue,
      String? whenFalse, Logic target) {
    if (whenTrue == null && whenFalse == null) {
      return null;
    }
    final t = whenTrue ?? _unassigned(target);
    final e = whenFalse ?? _unassigned(target);
    return t == e ? t : _bind(target.name, _select(condition(), t, e));
  }

  String _caseZCondition(String subject, Logic value) {
    if (value is! Const) {
      throw LeanSynthesisException('CaseZ items must be constants.');
    }
    final v = value.value;
    if (_x) {
      // A Z in the subject is a wildcard too, and an X must match exactly.
      return 'Rohd.LV.matchZ $subject ${_literal(v, '${v.width}')}';
    }
    var mask = BigInt.zero;
    var bits = BigInt.zero;
    for (var i = 0; i < v.width; i++) {
      final bit = v[i];
      if (bit == LogicValue.z) {
        continue;
      }
      if (!bit.isValid) {
        throw LeanSynthesisException('CaseZ item has X bits.');
      }
      mask |= BigInt.one << i;
      if (bit == LogicValue.one) {
        bits |= BigInt.one << i;
      }
    }
    final masked = _bind('casez', '$subject &&& $mask#${v.width}');
    return '$masked = $bits#${v.width}';
  }

  // ---------------------------------------------------------------------------
  // Primitive gates
  // ---------------------------------------------------------------------------

  /// Whether primitive [m] is the same operation at every operand width, so
  /// that its operands may keep a symbolic width.
  static bool _isWidthUniform(Module m) =>
      m is NotGate ||
      m is And2Gate ||
      m is Or2Gate ||
      m is Xor2Gate ||
      m is Add ||
      m is Subtract ||
      m is Multiply ||
      m is Divide ||
      m is Modulo ||
      m is Power ||
      m is Equals ||
      m is NotEquals ||
      m is LessThan ||
      m is GreaterThan ||
      m is LessThanOrEqual ||
      m is GreaterThanOrEqual ||
      m is AndUnary ||
      m is OrUnary ||
      m is RShift ||
      m is ARShift ||
      m is LShift;

  /// Terms for every input of width-uniform primitive [m].
  ///
  /// The operands share one width, which the result [port] shares too when
  /// it is as wide as they are; a one-bit flag result is concrete. A shift
  /// amount has a width of its own.
  List<String> _uniformOperands(Module m, Logic port) {
    final inputs = m.inputs.values.toList();
    final isShift = m is RShift || m is ARShift || m is LShift;
    final operands = isShift ? [inputs.first] : inputs;
    for (final operand in operands.skip(1)) {
      _unify(operands.first, operand);
    }
    final isFlag = m is AndUnary ||
        m is OrUnary ||
        m is Equals ||
        m is NotEquals ||
        m is LessThan ||
        m is GreaterThan ||
        m is LessThanOrEqual ||
        m is GreaterThanOrEqual ||
        (m is Add && !identical(port, m.sum));
    if (isFlag) {
      _concretize(port);
    } else {
      _unify(operands.first, port);
    }
    return inputs.map(_arg).toList();
  }

  /// Terms for every input of computing primitive [m], whose operands (and
  /// result [port]) therefore have concrete widths.
  List<String> _operands(Module m, Logic port) {
    _concretize(port);
    m.inputs.values.forEach(_concretize);
    return m.inputs.values.map(_arg).toList();
  }

  String _primitive(Module m, Logic port) {
    if (m is Mux) {
      final ports = m.inputs.values.toList();
      final control = _control(ports[0]);
      _unify(ports[1], ports[2]);
      _unify(ports[1], port);
      final d0 = _arg(ports[1]);
      final d1 = _arg(ports[2]);
      return _x
          ? 'Rohd.LV.mux $control $d1 $d0'
          : 'if $control = 1#1 then $d1 else $d0';
    }
    if (m is Passthrough) {
      final input = m.inputs.values.single;
      _unify(input, port);
      return _arg(input);
    }
    final args =
        _isWidthUniform(m) ? _uniformOperands(m, port) : _operands(m, port);
    return _x ? _fourStateGate(m, port, args) : _gate(m, port, args);
  }

  /// The four-state term for primitive [m] applied to the terms [args].
  String _fourStateGate(Module m, Logic port, List<String> args) {
    String named(String function) => 'Rohd.LV.$function ${args.join(' ')}';
    if (m is RShift || m is ARShift || m is LShift) {
      final amount = _constantDriving(m.inputs.values.elementAt(1));
      final shift =
          switch (m) { LShift() => 'shl', RShift() => 'shr', _ => 'sar' };
      return amount != null && amount.isValid
          ? 'Rohd.LV.${shift}N ${args[0]} '
              '${_shiftAmount(amount.toBigInt(), m.inputs.values.first)}'
          : named(shift);
    }
    if (m is BusSubset || m is Concat) {
      // Wiring is the same in both forms, given the right primitives.
      return _gate(m, port, args);
    }
    if (m is ReplicationOp) {
      final count = port.width ~/ m.inputs.values.single.width;
      return 'Rohd.LV.replicate $count ${args.single}';
    }
    final function = switch (m) {
      NotGate() => 'not',
      And2Gate() => 'and',
      Or2Gate() => 'or',
      Xor2Gate() => 'xor',
      AndUnary() => 'andR',
      OrUnary() => 'orR',
      Equals() => 'eq',
      NotEquals() => 'ne',
      IndexGate() => 'index',
      _ => null,
    };
    if (function != null) {
      return named(function);
    }
    // Every other operator yields X in every bit unless all of its operands
    // are known, and division also unless the divisor is not zero; it is
    // then the two-state operator.
    final known = [
      for (final arg in args) 'Rohd.LV.known $arg',
      if (m is Divide || m is Modulo)
        '${args[1]}.val != 0#${_w(m.inputs.values.elementAt(1))}',
    ].join(' && ');
    final values = [for (final arg in args) '$arg.val'];
    return 'Rohd.LV.guard ($known) (${_gate(m, port, values)})';
  }

  /// The two-state term for primitive [m] applied to the terms [args].
  String _gate(Module m, Logic port, List<String> args) {
    if (m is NotGate) {
      return '~~~${args.single}';
    }
    if (m is Power) {
      return 'Rohd.pow ${args[0]} ${args[1]}';
    }
    if (m is And2Gate ||
        m is Or2Gate ||
        m is Xor2Gate ||
        m is Subtract ||
        m is Multiply ||
        m is Divide ||
        m is Modulo) {
      final op = switch (m) {
        And2Gate() => '&&&',
        Or2Gate() => '|||',
        Xor2Gate() => '^^^',
        Subtract() => '-',
        Multiply() => '*',
        Divide() => '/',
        _ => '%',
      };
      return '${args[0]} $op ${args[1]}';
    }
    if (m is Add) {
      if (identical(port, m.sum)) {
        return '${args[0]} + ${args[1]}';
      }
      final operandWidth = _w(m.inputs.values.first);
      final w = int.tryParse(operandWidth) == null
          ? '($operandWidth + 1)'
          : '${m.width + 1}';
      final wide = _bind('${port.name}_wide',
          'BitVec.setWidth $w ${args[0]} + BitVec.setWidth $w ${args[1]}');
      return 'BitVec.ofBool (BitVec.msb $wide)';
    }
    if (m is Equals ||
        m is NotEquals ||
        m is LessThan ||
        m is GreaterThan ||
        m is LessThanOrEqual ||
        m is GreaterThanOrEqual) {
      final a = args[0];
      final b = args[1];
      final bool = switch (m) {
        Equals() => '$a == $b',
        NotEquals() => '$a != $b',
        LessThan() => 'BitVec.ult $a $b',
        GreaterThan() => 'BitVec.ult $b $a',
        LessThanOrEqual() => 'BitVec.ule $a $b',
        _ => 'BitVec.ule $b $a',
      };
      return 'BitVec.ofBool ($bool)';
    }
    if (m is AndUnary || m is OrUnary || m is XorUnary) {
      final a = args.single;
      final w = m.inputs.values.single.width;
      if (m is AndUnary) {
        return 'BitVec.ofBool ($a == BitVec.allOnes'
            ' ${_w(m.inputs.values.single)})';
      }
      if (m is OrUnary) {
        return 'BitVec.ofBool ($a != 0#${_w(m.inputs.values.single)})';
      }
      if (w == 1) {
        return a;
      }
      final bits = List.generate(w, (i) => 'BitVec.getLsbD $a $i').join(' ^^ ');
      return 'BitVec.ofBool ($bits)';
    }
    if (m is RShift || m is ARShift || m is LShift) {
      // Inputs are registered as the value, then the shift amount. A
      // constant amount is written as a number, which is the same at every
      // operand width.
      final a = args[0];
      final constant = _constantDriving(m.inputs.values.elementAt(1));
      if (constant != null && constant.isValid) {
        final amount = _shiftAmount(constant.toBigInt(), m.inputs.values.first);
        return switch (m) {
          LShift() => '$a <<< $amount',
          RShift() => '$a >>> $amount',
          _ => 'BitVec.sshiftRight $a $amount',
        };
      }
      // A shift by a signal limits the amount to the width shifted, so that
      // the model can be evaluated when the amount is huge.
      final s = args[1];
      if (m is LShift) {
        return 'Rohd.shl $a $s';
      }
      if (m is RShift) {
        return 'Rohd.shr $a $s';
      }
      return 'Rohd.sar $a $s';
    }
    if (m is BusSubset) {
      final a = args.single;
      if (m.startIndex > m.endIndex) {
        // A reversed slice reverses bit order: result bit 0 is
        // original[startIndex].
        return _concat([
          for (var i = m.endIndex; i <= m.startIndex; i++) _extract(a, i, 1)
        ]);
      }
      return _extract(a, m.startIndex, m.endIndex - m.startIndex + 1);
    }
    if (m is Concat) {
      // ROHD registers `in0` as the LSB-most signal.
      return _concat(args.reversed);
    }
    if (m is ReplicationOp) {
      final n = port.width ~/ m.inputs.values.single.width;
      return 'BitVec.replicate $n ${args.single}';
    }
    if (m is IndexGate) {
      // Inputs are registered as the original, then the index.
      return 'BitVec.ofBool '
          '(BitVec.getLsbD ${args[0]} (BitVec.toNat ${args[1]}))';
    }
    throw LeanSynthesisException('Unsupported primitive ${m.runtimeType}.');
  }

  // ---------------------------------------------------------------------------
  // Naming
  // ---------------------------------------------------------------------------

  static const _structureReserved = {
    'mk',
    'rec',
    'recOn',
    'casesOn',
    'noConfusion',
    'out',
    'next',
    'init',
    'cycle',
    'step',
    'run',
    'runState',
    'cycleIn',
    'stepIn',
    'inputs',
    'Out',
    'State',
    'In',
    'Cycle',
    'Moore',
    'moore',
  };

  static const _leanKeywords = {
    'at', 'by', 'do', 'if', 'then', 'else', 'fun', 'let', 'have', 'show', //
    'from', 'with', 'end', 'match', 'where', 'deriving', 'structure', 'def',
    'theorem', 'open', 'import', 'namespace', 'section', 'variable',
    'instance', 'class', 'inductive', 'in', 'for', 'unless', 'return',
    'mut', 'try', 'catch', 'finally', 'partial', 'private', 'protected',
    'abbrev', 'example', 'axiom', 'opaque', 'macro', 'syntax', 'notation',
    'infix', 'infixl', 'infixr', 'prefix', 'postfix', 'set_option',
    'universe', 'local', 'scoped', 'attribute', 'calc', 'exists', 'forall',
    'true', 'false', 'nomatch', 'nofun', 'omit', 'include', 'extends',
    'using', 'termination_by', 'decreasing_by', 'sorry', 'rfl', 'Type',
    'Prop', 'Sort', 'BitVec', 'Bool', 'Nat', 'List', 'Option', 'Int',
    'String', 'Rohd',
  };

  /// Sanitizes a ROHD name into a Lean identifier (not yet uniquified).
  static String _sanitize(String name) {
    var s = name.replaceAll(RegExp('[^A-Za-z0-9_]'), '_');
    s = s.replaceFirst(RegExp('^_+'), '');
    if (s.isEmpty) {
      s = 'sig';
    }
    if (RegExp('^[0-9]').hasMatch(s)) {
      s = 'x$s';
    }
    if (_leanKeywords.contains(s)) {
      s = '${s}_';
    }
    return s;
  }
}
