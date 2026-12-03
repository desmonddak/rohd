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

/// What the users of a module may rely on, as something simpler that it
/// behaves as.
///
/// A contract stands for every module that [appliesTo] accepts, so what is
/// proved of a parent from the contracts of its submodules holds whichever
/// modules are put there, once each is shown to meet its contract.
///
/// What a module behaves as is said in one of two ways. For a module
/// without state, [outputs] gives each output as a Lean term over the
/// inputs. For any module, [reference] builds another module with the same
/// ports, which it is to match in every cycle: every output the same, from
/// states that [stateMap] relates.
class LeanContract {
  /// What the contract is called in the names of its checks.
  final String name;

  /// Whether this is the contract of a module.
  final bool Function(Module module) appliesTo;

  /// What each output of a module is, by the name of its port: a Lean term
  /// over the names of the input ports.
  final Map<String, String> Function(Module module)? outputs;

  /// A module that a module is to behave as, with ports of the same names
  /// and widths. It need not have been built.
  final Module Function(Module module)? reference;

  /// The state of the [reference] that corresponds to a state `s` of a
  /// module, as a Lean term, for a module with state. Without this, each
  /// register of the reference is the register of the same name in the
  /// module.
  final String Function(Module module)? stateMap;

  /// The hand-written Lean modules that the terms need.
  final List<String> imports;

  /// The namespaces in which the terms are written.
  final List<String> opens;

  /// The definitions in the terms that a proof unfolds.
  final List<String> specifications;

  /// Tactics completing each checked refinement after definitions unfold.
  ///
  /// The default targets finite bitvectors. Symbolic contracts should give
  /// width-independent tactics such as `simp` or apply general lemmas.
  final String proof;

  /// A contract called [name] that says what each output is.
  const LeanContract(this.name,
      {required this.appliesTo,
      required Map<String, String> Function(Module module) this.outputs,
      this.imports = const [],
      this.opens = const [],
      this.specifications = const [],
      this.proof = 'bv_decide'})
      : reference = null,
        stateMap = null;

  /// A contract called [name] that gives a module to behave as.
  const LeanContract.reference(this.name,
      {required this.appliesTo,
      required Module Function(Module module) this.reference,
      this.stateMap,
      this.proof = 'bv_decide'})
      : outputs = null,
        imports = const [],
        opens = const [],
        specifications = const [];
}

/// What a model puts in place of a submodule: the definition called
/// `name`, which is the model of `reference` if that is given and
/// otherwise takes the inputs of the submodule in their order.
typedef LeanStandIn = ({String name, Module? reference});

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
  /// arithmetic, comparison, reduction, dynamic-index and shift gates. Slicing,
  /// concatenating or extending a signal fixes its
  /// width. Each group of connected symbolic signals shares one implicit
  /// `Nat` parameter (named `w_<port>` after its first input port), so a
  /// theorem proved about the generated definition holds for every width.
  ///
  /// A theorem about the definition applies to an instance of the design
  /// exactly when that instance produces the same definition (the same
  /// content hash): a generator that chooses a constant, a shift amount or
  /// a structure from the width yields a different one.
  final bool genericWidths;

  /// Explicit generator parameters and viable-region constraints per module.
  ///
  /// Unlike [genericWidths], this retains declared dependent widths and
  /// parameter-dependent slice bounds, replication counts, and independently
  /// declared fields of fixed structured layouts. Expressions are checked
  /// against the built configuration; they are never guessed
  /// from coincidentally equal integer widths. Unannotated modules continue
  /// to follow [genericWidths].
  ///
  /// Also supports [fourState], transporting both rails through equal-width
  /// casts, symbolic wiring and fixed structured layouts. Symbolic-width
  /// invalid constants must be uniformly X or Z; mixed invalid-bit patterns
  /// require concrete widths. This also composes with [eventDriven].
  final LeanParameterization? Function(Module module)? parameterization;

  /// Whether a step consumes an input event instead of an assumed clock edge.
  ///
  /// Tracks previous clock/reset levels. Registers update only on their
  /// declared edges, including asynchronous assertion; release alone holds
  /// their state. Clocks connect directly to module inputs; reset inputs may
  /// also pass through inversion for active-low reset. Models
  /// start with low trigger history and do not model derived-clock glitches,
  /// delta cycles, or metastability. With [fourState], direct-input clock and
  /// asynchronous-reset triggers follow SystemVerilog X/Z edge rules.
  /// Dynamic asynchronous reset values are sampled on triggering events,
  /// not followed between edges. ROHD's invalid-trigger
  /// poisoning is a separate interpretation, not the generated model's edge
  /// rule.
  ///
  /// `cycle.out` observes the pre-event state without a reset-level mask for
  /// four-state models or dynamic reset values. Legacy two-state constant
  /// resets retain their visible reset level.
  /// `run` instead records settled outputs after each event's state update.
  final bool eventDriven;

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
  /// modeled only while it is known in cycle mode. Four-state [eventDriven]
  /// models instead track clock and reset events, including X/Z transitions.
  ///
  /// Four-state definitions are named with [definitionSuffix], so that the
  /// two-state and four-state models of a design can be used together.
  final bool fourState;

  /// Whether the values worked out on the way to an output are called
  /// `t`, `t_0` and so on, and not after the signals that hold them.
  ///
  /// The names of signals inside a module often hold the name it was given
  /// where it was placed, so two modules that are the same hardware differ
  /// in them, and so do their definitions. With this they are one
  /// definition, and what is proved of one is proved of the other. The
  /// names of ports and of registers are kept, being what theorems are
  /// stated with.
  final bool plainLocals;

  /// Creates a synthesizer emitting Lean 4 models.
  LeanSynthesizer({
    this.library = 'Rohd',
    this.invalidConstantsAsZero = false,
    this.genericWidths = false,
    this.fourState = false,
    this.plainLocals = false,
    this.parameterization,
    this.eventDriven = false,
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

  /// The structures of each modeled [Module], by suffix, whose equality
  /// cannot be decided.
  final Expando<Set<String>> _undecided = Expando('undecided');

  /// What holds each field of [module]'s `State` structure, keyed by field
  /// name, once [module] has been modeled by this synthesizer.
  ///
  /// A value is either the [Logic] whose simulated value is that register's
  /// contents, or the child [Module] whose own state the field contains.
  ///
  /// Event histories have no physical register counterpart; this operation
  /// rejects [eventDriven] models rather than return an incomplete state map.
  Map<String, Object> stateElements(Module module) {
    if (eventDriven) {
      throw LeanSynthesisException('Physical register-state capture does not '
          'include event history. Replay event vectors instead.');
    }
    return Map.unmodifiable(_stateElements[module] ?? const {});
  }

  void _ensureModeled(Module module) {
    if (_mooreOutputs[module] == null) {
      _LeanModuleBuilder.analyze(module, (_) => 'Probe', 'Probe', this);
    }
  }

  /// The names of the outputs of [module] that depend only on its state.
  Set<String> mooreOutputs(Module module) {
    _ensureModeled(module);
    return Set.unmodifiable(_mooreOutputs[module]!);
  }

  /// For each output of [module], by name, the names of the inputs that
  /// its value in a cycle depends on.
  Map<String, Set<String>> outputSupport(Module module) {
    _ensureModeled(module);
    return Map.unmodifiable(_outputSupport[module]!);
  }

  /// A synthesizer with the options of this one, which has modeled
  /// nothing.
  LeanSynthesizer copy() => LeanSynthesizer(
      library: library,
      invalidConstantsAsZero: invalidConstantsAsZero,
      genericWidths: genericWidths,
      parameterization: parameterization,
      eventDriven: eventDriven,
      fourState: fourState,
      plainLocals: plainLocals);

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
      module is ArrayIndex ||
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
  bool generatesDefinition(Module module) =>
      module is ArrayIndex || !isInlinedPrimitive(module);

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

  /// What is put in place of each submodule that is replaced.
  final Map<Module, LeanStandIn> standIns;

  late final _LeanModuleBuilder _builder = _LeanModuleBuilder.analyze(module,
      (m) => childToken(getInstanceTypeOfModule(m)), selfToken, synthesizer,
      standIns: standIns);

  String get _template => _builder.source;

  /// Builds the Lean model of [module].
  ///
  /// With [standIns], each submodule there is replaced by the definition
  /// given for it, and named for its place and not for what it is, so that
  /// the model is the same whatever module is there.
  LeanSynthesisResult(
      super.module, super.getInstanceTypeOfModule, this.synthesizer,
      {this.standIns = const {}});

  /// This model with each submodule in [standIns] replaced by what is
  /// given for it.
  LeanSynthesisResult abstracted(Map<Module, LeanStandIn> standIns) =>
      LeanSynthesisResult(module, getInstanceTypeOfModule, synthesizer,
          standIns: standIns);

  /// The name in the model of each submodule that has a definition.
  Map<Module, String> get instanceNames =>
      Map.unmodifiable(_builder._instanceOf);

  /// The synthesis-time type name of the definition of [submodule].
  String synthNameOf(Module submodule) => getInstanceTypeOfModule(submodule);

  /// Whether the generated model is a transition system (has state).
  bool get isSequential => LeanSynthesizer.isSequential(module);

  /// Names of the implicit symbolic-width parameters of this definition, in
  /// declaration order; empty unless [LeanSynthesizer.genericWidths] found
  /// signals whose width can be symbolic.
  List<String> get widthParameters => List.unmodifiable(_builder.widthParams);

  /// Values instantiating the symbolic parameters in this built configuration.
  Map<String, int> get widthParameterValues =>
      Map.unmodifiable(_builder.classes?.declaration?.values ??
          {
            for (final parameter in widthParameters)
              parameter: module.inputs.values
                  .firstWhere(
                      (input) => _builder.widthParamOf(input) == parameter)
                  .width
          });

  /// Whether this definition has explicit parameter provenance.
  bool get hasExplicitParameters => _builder.classes?.declaration != null;

  /// Whether model functions take evidence of the generated `Valid` region.
  bool get requiresValidity => _builder.requiresValidity;

  /// The generated region proposition, without binding its parameters.
  String? get validityExpression {
    if (!hasExplicitParameters) {
      return null;
    }
    final constraints =
        _builder._regionConstraints.map((c) => c.lean).toSet().join(' ∧ ');
    return constraints.isEmpty ? 'True' : constraints;
  }

  /// Model state fields, including event histories and nested child state.
  ///
  /// Unlike physical register capture, this includes trigger input signals
  /// as the identities of their previous-level fields.
  Map<String, Object> get modelStateElements =>
      Map.unmodifiable(_builder._stateElementOf);

  /// A port's width as a Lean expression, including dependent expressions.
  String widthExpressionOf(String name) {
    final port = module.inputs[name] ?? module.outputs[name];
    if (port == null) {
      throw ArgumentError.value(name, 'name', 'Not a module port.');
    }
    return _builder._w(port);
  }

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
  final LeanParameterization? declaration;
  final Map<Logic, LeanWidthExpr> expressions;
  final List<LeanParameterPredicate> constraints;
  final bool requiresValidity;

  _WidthSignature(this.representatives, this.parameterOf)
      : declaration = null,
        expressions = const {},
        constraints = const [],
        requiresValidity = false;

  _WidthSignature.explicit(this.declaration, this.expressions, this.constraints,
      {required this.requiresValidity})
      : representatives = const [],
        parameterOf = const {};
}

/// Union-find over signals that must share a width, tracking which classes
/// are forced to a concrete width by a use that depends on the width.
class _WidthClasses {
  final LeanParameterization? declaration;
  final Map<LogicStructure, List<LeanWidthExpr>> arrayDimensions =
      Map.identity();
  final Map<Logic, Logic> _parent = Map.identity();
  final Set<Logic> _concrete = Set.identity();
  final Set<Logic> _withInput = Set.identity();
  final Map<Logic, LeanWidthExpr> _resolved = Map.identity();
  final Map<
      Logic,
      ({
        List<Logic> inputs,
        LeanWidthExpr Function(List<LeanWidthExpr>) build
      })> _recipes = Map.identity();
  final Map<Logic, LeanWidthExpr> _declared = Map.identity();
  final List<({LeanWidthExpr left, LeanWidthExpr right})> equalities = [];
  final Set<Logic> _transportSignals = Set.identity();

  bool needsTransport(Logic signal) =>
      _transportSignals.any((other) => identical(root(other), root(signal)));

  _WidthClasses([this.declaration]) {
    _declared.addAll(declaration?.widths ?? {});
    arrayDimensions.addAll(declaration?.arrayDimensions ?? {});
  }

  void declareDimensions(LogicStructure array, List<LeanWidthExpr> dimensions) {
    final old = arrayDimensions[array];
    if (old != null &&
        (old.length != dimensions.length ||
            Iterable<int>.generate(old.length)
                .any((i) => old[i].equalityKey != dimensions[i].equalityKey))) {
      throw LeanSynthesisException(
          'Conflicting symbolic array dimensions for ${array.name}.');
    }
    arrayDimensions[array] = dimensions;
  }

  void declare(Logic signal, LeanWidthExpr expression) {
    if (!frozen) {
      final previous = _declared[signal];
      if (previous != null &&
          previous.equalityKey != expression.equalityKey &&
          declaration?.widthEqualityProof == null) {
        throw LeanSynthesisException(
            'Conflicting symbolic widths for ${signal.name}.');
      }
      if (previous != null && previous.lean != expression.lean) {
        equalities.add((left: previous, right: expression));
        _transportSignals.add(signal);
      }
      _declared[signal] = expression;
    }
  }

  void derive(Logic signal, List<Logic> inputs,
      LeanWidthExpr Function(List<LeanWidthExpr>) build) {
    if (!frozen) {
      _recipes[signal] = (inputs: inputs, build: build);
    }
  }

  LeanWidthExpr expressionOf(Logic signal) =>
      _resolved[root(signal)] ?? LeanWidthExpr.constant(signal.width);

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
    final explicit = declaration;
    if (explicit != null) {
      for (final entry in explicit.values.entries) {
        if (entry.value < 0) {
          throw LeanSynthesisException(
              'Parameter ${entry.key} must be a natural number.');
        }
      }
      final visiting = Set<Logic>.identity();
      LeanWidthExpr resolve(Logic signal) {
        final r = root(signal);
        final cached = _resolved[r];
        if (cached != null) {
          return cached;
        }
        if (!visiting.add(r)) {
          throw LeanSynthesisException(
              'Cyclic dependent-width equations at ${signal.name}.');
        }
        final candidates = [
          for (final entry in _declared.entries)
            if (identical(root(entry.key), r)) entry.value,
          for (final entry in _recipes.entries)
            if (identical(root(entry.key), r))
              entry.value.build(entry.value.inputs.map(resolve).toList()),
        ];
        final expression =
            candidates.firstOrNull ?? LeanWidthExpr.constant(signal.width);
        if (explicit.widthEqualityProof == null &&
            candidates
                .any((other) => other.equalityKey != expression.equalityKey)) {
          throw LeanSynthesisException('Incompatible dependent-width '
              'expressions at ${signal.name}: '
              '${candidates.map((e) => e.lean).join(', ')}. '
              'No unconditional algebraic width equality was established.');
        }
        for (final other in candidates) {
          if (other.lean != expression.lean) {
            equalities.add((left: other, right: expression));
            _transportSignals.add(signal);
          }
          if (other.evaluate(explicit.values) != BigInt.from(signal.width)) {
            throw LeanSynthesisException(
                'Declared width ${other.lean} does not match ${signal.name}.');
          }
        }
        if (expression.evaluate(explicit.values) != BigInt.from(signal.width)) {
          throw LeanSynthesisException('Declared width ${expression.lean} '
              'does not match ${signal.name} (${signal.width}).');
        }
        if (_concrete.contains(r) && int.tryParse(expression.lean) == null) {
          throw LeanSynthesisException('A width-dependent use of '
              '${signal.name} does not support ${expression.lean}.');
        }
        visiting.remove(r);
        return _resolved[r] = expression;
      }

      [..._declared.keys, ..._recipes.keys].forEach(resolve);
    }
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
  final _regionConstraints = <LeanParameterPredicate>[];
  final _namedChildArguments = <Module, String>{};
  final Map<Logic, LeanWidthExpr> _childPortWidths = Map.identity();
  final _usedSlices = <BusSubset>{};
  final _usedReplications = <ReplicationOp>{};
  final _usedArrays = <LogicStructure>{};
  final _usedArrayIndices = <Logic>{};
  final _usedArrayTransposes = <LogicStructure>{};
  final _usedArrayPermutations = <LogicStructure>{};
  final _usedArrayRegisterBanks = <LogicStructure>{};
  final _usedCaseZPatterns = <Const>{};
  final Map<Logic, String> _triggerHistory = Map.identity();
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
  late String _validName;
  bool requiresValidity = false;

  /// What is put in place of each submodule that is replaced.
  final Map<Module, LeanStandIn> standIns;

  /// The types of the structures whose equality cannot be decided.
  final _undecided = <String>{};

  /// How many submodules have been replaced.
  int _replaced = 0;

  _LeanModuleBuilder(
      this.module, this.typeOf, this.selfName, this.synth, this.classes,
      {this.standIns = const {}}) {
    _structureReserved.forEach(_scope.unique);
    _scope.unique('s');
  }

  /// Builds the model of [module], inferring symbolic widths first when
  /// enabled, and records what parents need to know about it.
  // ignore: prefer_constructors_over_static_methods
  static _LeanModuleBuilder analyze(Module module,
      String Function(Module) typeOf, String selfName, LeanSynthesizer synth,
      {Map<Module, LeanStandIn> standIns = const {}}) {
    _WidthClasses? classes;
    final declaration = synth.parameterization?.call(module);
    if (synth.genericWidths || declaration != null) {
      // A first pass discovers how every signal is used; its output is
      // discarded and the definition is rebuilt with the settled classes.
      classes = _WidthClasses(declaration);
      _LeanModuleBuilder(module, typeOf, selfName, synth, classes,
              standIns: standIns)
          ._build();
      classes.freeze(module.inputs.values);
    }
    final builder = _LeanModuleBuilder(module, typeOf, selfName, synth, classes,
        standIns: standIns);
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
    if (c.declaration != null) {
      _propagateArrayDimensions(a, b);
      if (a is TypedLogicArray<Logic, Object?> &&
          b is TypedLogicArray<Logic, Object?>) {
        final ad = c.arrayDimensions[a];
        final bd = c.arrayDimensions[b];
        if (ad != null) {
          c.declareDimensions(b, ad);
        }
        if (bd != null) {
          c.declareDimensions(a, bd);
        }
        if (ad != null || bd != null) {
          final al = a.leafElements;
          final bl = b.leafElements;
          if (al.length != bl.length) {
            throw LeanSynthesisException(
                'Symbolic arrays must have matching element layouts.');
          }
          for (var index = 0; index < al.length; index++) {
            c.unify(al[index], bl[index]);
          }
        }
      }
      _layout(a);
      _layout(b);
    } else if (a is LogicStructure || b is LogicStructure) {
      c
        ..concretize(a)
        ..concretize(b);
    }
    c.unify(a, b);
  }

  void _propagateArrayDimensions(Logic a, Logic b) {
    if (a is! LogicStructure || b is! LogicStructure) {
      return;
    }
    if (a is TypedLogicArray<Logic, Object?> &&
        b is TypedLogicArray<Logic, Object?>) {
      final ad = classes!.arrayDimensions[a];
      final bd = classes!.arrayDimensions[b];
      if (ad != null) {
        classes!.declareDimensions(b, ad);
      }
      if (bd != null) {
        classes!.declareDimensions(a, bd);
      }
      if (a.arrayElements.length == b.arrayElements.length) {
        for (var i = 0; i < a.arrayElements.length; i++) {
          _propagateArrayDimensions(a.arrayElements[i], b.arrayElements[i]);
        }
      }
    } else if (a.elements.length == b.elements.length) {
      for (var i = 0; i < a.elements.length; i++) {
        _propagateArrayDimensions(a.elements[i], b.elements[i]);
      }
    }
  }

  void _concretize(Logic logic) => classes?.concretize(logic);

  void _layout(Logic logic) {
    if (logic is! LogicStructure) {
      return;
    }
    if (logic.elements.isEmpty) {
      throw LeanSynthesisException('Zero-width structure ${logic.name}.');
    }
    if (classes?.declaration == null) {
      _concretize(logic);
      logic.elements.forEach(_concretize);
      return;
    }
    final dimensions = classes!.arrayDimensions[logic];
    if (dimensions != null) {
      _usedArrays.add(logic);
      if (logic is! TypedLogicArray<Logic, Object?> ||
          dimensions.length != logic.dimensions.length) {
        throw LeanSynthesisException(
            'Symbolic array dimensions require a matching array rank '
            'for ${logic.name}.');
      }
      for (final (index, dimension) in dimensions.indexed) {
        if (dimension.evaluate(classes!.declaration!.values) !=
            BigInt.from(logic.dimensions[index])) {
          throw LeanSynthesisException(
              'Symbolic array dimension $index does not match ${logic.name}.');
        }
        _regionConstraints.add(const LeanWidthExpr.constant(0).lt(dimension));
      }
      final elements = logic.arrayElements;
      final fields = <List<Logic>>[
        for (final element in elements) ...[
          if (element is LogicStructure) element.leafElements else [element]
        ]
      ];
      elements.forEach(_layout);
      final fieldCount = fields.first.length;
      classes!.derive(logic, [...elements, ...fields.expand((e) => e)],
          (widths) {
        final elementWidth = widths.first;
        if (widths
            .take(elements.length)
            .any((width) => width.equalityKey != elementWidth.equalityKey)) {
          throw LeanSynthesisException(
              'Nonuniform symbolic element layout for ${logic.name}.');
        }
        final fieldWidths = widths.skip(elements.length).toList();
        for (var index = fieldCount; index < fieldWidths.length; index++) {
          if (fieldWidths[index].equalityKey !=
              fieldWidths[index % fieldCount].equalityKey) {
            throw LeanSynthesisException(
                'Nonuniform symbolic element layout for ${logic.name}.');
          }
        }
        return dimensions.reversed
            .fold(elementWidth, (width, dimension) => dimension * width);
      });
      return;
    }
    logic.elements.forEach(_layout);
    classes!.derive(logic, logic.elements.reversed.toList(),
        (widths) => widths.reduce((a, b) => a + b));
  }

  static Iterable<Logic> _layoutSignals(Logic logic) sync* {
    yield logic;
    if (logic is LogicStructure) {
      for (final element in logic.elements) {
        yield* _layoutSignals(element);
      }
    }
  }

  /// The width of [logic] as a Lean term: a parameter name or a numeral.
  String _w(Logic logic) => classes?.declaration != null && classes!.frozen
      ? classes!.expressionOf(logic).lean
      : widthParamOf(logic) ?? '${logic.width}';

  static const _widthNormalization = 'Nat.add_assoc, Nat.add_comm, '
      'Nat.add_left_comm, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, '
      'Nat.mul_add, Nat.add_mul, Nat.zero_add, Nat.add_zero, '
      'Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.mul_one, Nat.two_mul';

  String _transport(String term, String width) {
    _imports.add(LeanSynthesizer.preludeModule);
    return '(${_x ? 'Rohd.LV' : 'BitVec'}.cast (m := $width) '
        '(by $_widthProof) ($term))';
  }

  String get _widthProof {
    final proof = classes?.declaration?.widthEqualityProof;
    return proof == null
        ? 'simp only [$_widthNormalization] <;> omega'
        : 'have := $_validName; '
            'simp only [$selfName.Valid] at this; $proof';
  }

  String get _validBinder => requiresValidity
      ? ' ($_validName : $selfName.Valid ${widthParams.join(' ')})'
      : '';

  String get _validArgument => requiresValidity ? ' $_validName' : '';

  LeanWidthExpr _widthExpr(Logic logic) =>
      classes?.expressionOf(logic) ?? LeanWidthExpr.constant(logic.width);

  /// The symbolic width parameter of [logic], if it has one.
  String? widthParamOf(Logic logic) {
    final c = classes;
    if (c?.declaration != null && c!.frozen) {
      final expression = c.expressionOf(logic).lean;
      return c.declaration!.values.containsKey(expression) ? expression : null;
    }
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
    if (classes?.declaration != null && int.tryParse(width) == null) {
      if (value == LogicValue.filled(value.width, LogicValue.x)) {
        return '(Rohd.LV.allX $width)';
      }
      if (value == LogicValue.filled(value.width, LogicValue.z)) {
        return '(Rohd.LV.mk (BitVec.allOnes $width) (BitVec.allOnes $width))';
      }
      throw LeanSynthesisException(
          'Mixed X/Z constants require a concrete width; '
          'no symbolic invalid-bit pattern was declared for $value.');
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
        _layout(port);
      }
    }
    final c = classes;
    final declaration = c?.declaration;
    if (declaration != null) {
      for (final parameter in declaration.values.keys) {
        if (!RegExp(r'^[A-Za-z][A-Za-z0-9_]*$').hasMatch(parameter) ||
            _leanKeywords.contains(parameter) ||
            _scope.unique(parameter) != parameter) {
          throw LeanSynthesisException(
              'Invalid or conflicting parameter name: $parameter.');
        }
        widthParams.add(parameter);
      }
      _regionConstraints.addAll(declaration.constraints);
      requiresValidity = declaration.widthEqualityProof != null;
    } else if (c != null && c.frozen) {
      for (final input in module.inputs.values) {
        if (c.isGeneric(input) &&
            !_widthParamOfRoot.containsKey(c.root(input))) {
          final name = _scope.unique('w_${_sanitize(input.name)}');
          _widthParamOfRoot[c.root(input)] = name;
          widthParams.add(name);
        }
      }
    }
    _validName = _scope.unique('hvalid');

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

    if (declaration != null && c!.frozen) {
      synth._signatures[module] = _WidthSignature.explicit(
          declaration,
          {
            for (final port in [
              ...module.inputs.values.expand(_layoutSignals),
              ...module.outputs.values.expand(_layoutSignals)
            ])
              port: c.expressionOf(port)
          },
          _regionConstraints,
          requiresValidity: requiresValidity);
    } else if (c != null && c.frozen) {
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
    if (c?.equalities.isNotEmpty ?? false) {
      _imports.add(LeanSynthesizer.preludeModule);
    }
    final buf = StringBuffer()
      ..writeln('-- Generated by the ROHD LeanSynthesizer. Do not edit.')
      ..writeln('import ${_x ? LeanSynthesizer.fourStateModule : core}');
    for (final imp in _imports.toList()..sort()) {
      buf.writeln('import $imp');
    }
    buf
      ..writeln()
      ..writeln('set_option maxRecDepth 4096')
      ..writeln('set_option linter.unusedVariables false')
      ..writeln()
      ..writeln('namespace ${synth.generatedNamespace}')
      ..writeln();

    if (declaration != null) {
      if (!_usedSlices.containsAll(declaration.slices.keys) ||
          !_usedReplications.containsAll(declaration.replications.keys)) {
        throw LeanSynthesisException(
            'A declared slice or replication is not in this model.');
      }
      if (!_usedArrays.containsAll(declaration.arrayDimensions.keys)) {
        throw LeanSynthesisException(
            'A declared symbolic array is not in this model.');
      }
      if (!_usedArrayIndices.containsAll(declaration.arrayIndices.keys)) {
        throw LeanSynthesisException(
            'A declared symbolic array index is not in this model.');
      }
      if (!_usedArrayRegisterBanks
          .containsAll(declaration.arrayRegisterBanks.keys)) {
        throw LeanSynthesisException('Unused symbolic array register bank.');
      }
      if (!_usedArrayPermutations
          .containsAll(declaration.arrayPermutations.keys)) {
        throw LeanSynthesisException('Unused symbolic array permutation.');
      }
      if (!_usedArrayTransposes.containsAll(declaration.arrayTransposes.keys)) {
        throw LeanSynthesisException(
            'A declared symbolic array transpose is not in this model.');
      }
      if (!_usedCaseZPatterns.containsAll(declaration.caseZPatterns.keys)) {
        throw LeanSynthesisException(
            'A declared symbolic CaseZ pattern is not in this model.');
      }
      for (final port in [...module.inputs.values, ...module.outputs.values]) {
        _regionConstraints.add(LeanWidthConstraint.less(
            const LeanWidthExpr.constant(0), _widthExpr(port)));
      }
      for (final expression in c!._resolved.values) {
        _regionConstraints
          ..addAll(expression.requirements)
          ..add(LeanWidthConstraint.less(
              const LeanWidthExpr.constant(0), expression));
      }
      for (final constraint in _regionConstraints.toList()) {
        _regionConstraints.addAll(constraint.requirements);
      }
      for (final constraint in _regionConstraints) {
        if (!constraint.holds(declaration.values)) {
          throw LeanSynthesisException(
              'Configuration is outside the viable region: '
              '${constraint.lean}.');
        }
      }
      final constraints =
          _regionConstraints.map((constraint) => constraint.lean).toSet();
      buf
        ..writeln('def $selfName.Valid$_structParams : Prop :=')
        ..writeln('  ${constraints.isEmpty ? 'True' : constraints.join(' ∧ ')}')
        ..writeln();
      for (final equality in c.equalities) {
        buf
          ..writeln('example$_defParams$_validBinder : '
              '${equality.left.lean} = ${equality.right.lean} := by')
          ..writeln('  $_widthProof')
          ..writeln();
      }
    }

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

    if (!_isSequential) {
      buf
        ..write(_depthFor(_lets.length))
        ..writeln('def $selfName$_defParams$_validBinder$params'
            ' : ${_type('Out')} :=');
      for (final l in _lets) {
        buf.writeln('  ${l.text}');
      }
      buf
        ..writeln('  $outLiteral')
        ..writeln();
    } else {
      final stateParam = '$_defParams$_validBinder (s : ${_type('State')})';
      final stepIn = requiresValidity
          ? '($selfName.stepIn$_validArgument)'
          : '$selfName.stepIn';
      final runOutput = synth.eventDriven
          ? '($selfName.cycleIn$_validArgument c.next i).out'
          : 'c.out';
      _writeStructure(buf, 'State', _stateFields);
      _writeStructure(buf, 'In', [
        for (final input in module.inputs.values)
          _Field(_inputNames[input]!, _ty(_w(input)))
      ]);
      _writeStructure(buf, 'Cycle', [
        _Field('out', _type('Out')),
        _Field('next', _type('State')),
      ]);
      buf
        ..write(_depthFor(_lets.length))
        ..writeln('def $selfName.cycle$stateParam$params'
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
      final mooreLets = _lets.where((l) => !l.inputDependent).toList();
      buf
        ..write(_depthFor(mooreLets.length))
        ..writeln('/-- Outputs that depend only on the state (Moore outputs);'
            ' agrees with `cycle` for any inputs. -/')
        ..writeln('def $selfName.moore$stateParam : ${_type('Moore')} :=');
      for (final l in mooreLets) {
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
        ..writeln('  ($selfName.cycle$_validArgument s$paramNames).out')
        ..writeln()
        ..writeln('def $selfName.step$stateParam$params : ${_type('State')} :=')
        ..writeln('  ($selfName.cycle$_validArgument s$paramNames).next')
        ..writeln()
        ..writeln('/-- An arbitrary (all-zero) starting state. -/')
        ..writeln('def $selfName.init$_defParams : ${_type('State')} :=')
        ..writeln('  ${_structLiteral({
              for (final f in _stateFields) f.name: f.initial!
            })}')
        ..writeln()
        ..writeln('def $selfName.cycleIn$stateParam'
            ' (i : ${_type('In')}) : ${_type('Cycle')} :=')
        ..writeln('  $selfName.cycle$_validArgument s'
            '${module.inputs.values.map((x) => ' i.${_inputNames[x]}').join()}')
        ..writeln()
        ..writeln('def $selfName.stepIn$stateParam'
            ' (i : ${_type('In')}) : ${_type('State')} :=')
        ..writeln('  ($selfName.cycleIn$_validArgument s i).next')
        ..writeln()
        ..writeln('/-- Outputs produced in each cycle while consuming the'
            ' inputs, starting from `s`. -/')
        ..writeln('def $selfName.run$stateParam :'
            ' List ${_type('In')} → List ${_type('Out')}')
        ..writeln('  | [] => []')
        ..writeln('  | i :: rest =>')
        ..writeln('    let c := $selfName.cycleIn$_validArgument s i')
        ..writeln('    $runOutput :: $selfName.run$_validArgument c.next rest')
        ..writeln()
        ..writeln('/-- The state reached after consuming the inputs from'
            ' `s`. -/')
        ..writeln('def $selfName.runState$stateParam'
            ' (inputs : List ${_type('In')}) : ${_type('State')} :=')
        ..writeln('  inputs.foldl $stepIn s')
        ..writeln();
    }

    buf.writeln('end ${synth.generatedNamespace}');
    return buf.toString();
  }

  /// The most `let` bindings of a definition written under the recursion
  /// depth of its file.
  ///
  /// Lean goes one level deeper for each binding: under the file's
  /// `maxRecDepth 4096` a definition of 4,068 bindings elaborates and one
  /// of 4,095 does not. What then uses the definition is elaborated against
  /// a name that is not defined, which takes memory without limit.
  static const _letsWithinFileDepth = 4000;

  /// The command, if one is needed, that lets Lean elaborate a definition
  /// of [lets] `let` bindings, to be written before it and its comment.
  ///
  /// A definition within the depth of its file is written as it always
  /// was, so that a check of it that is recorded still stands.
  static String _depthFor(int lets) => lets <= _letsWithinFileDepth
      ? ''
      : 'set_option maxRecDepth ${4096 + 2 * lets} in\n';

  void _writeStructure(StringBuffer buf, String suffix, List<_Field> fields) {
    // Lean generates extensionality lemmas and decidable equality in time
    // that grows faster than the square of the number of fields: seconds
    // for the 64 outputs of a prefix tree, which no proof uses.
    final small = fields.length <= LeanSynthesizer.maxExtensionalFields;
    // Equality can be decided only if it can be of every field, which it
    // cannot of a structure too large to have had it derived.
    final decidable =
        small && !fields.any((field) => _undecided.contains(field.type));
    if (!decidable) {
      _undecided.add(_type(suffix));
      (synth._undecided[module] ??= {}).add(suffix);
    }
    buf.writeln('${small ? '@[ext] ' : ''}'
        'structure $selfName.$suffix$_structParams where');
    for (final f in fields) {
      buf.writeln('  ${f.name} : ${f.type}');
    }
    buf
      ..writeln('  deriving Repr${decidable ? ', DecidableEq' : ''}')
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
    final name = _scope.unique(synth.plainLocals ? 't' : _sanitize(hint));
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
    final term = _compute(logic);
    final result = _bind(
        logic.name,
        classes?.declaration != null &&
                classes!.frozen &&
                classes!.needsTransport(logic) &&
                !_inputNames.containsKey(logic)
            ? _transport(term, _w(logic))
            : term);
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
    final bank = classes?.declaration?.arrayRegisterBanks[logic];
    if (bank != null && logic is LogicStructure) {
      return _arrayRegisterBank(logic, bank);
    }
    final permutation = classes?.declaration?.arrayPermutations[logic];
    if (permutation != null && logic is LogicStructure) {
      return _arrayPermutation(logic, permutation);
    }
    final transposeSource = classes?.declaration?.arrayTransposes[logic];
    if (transposeSource != null && logic is LogicStructure) {
      return _arrayTranspose(logic, transposeSource);
    }
    if (module is ArrayIndex &&
        identical(logic, (module as ArrayIndex).selected)) {
      return _primitive(module, logic);
    }
    if (module is ArrayMap && identical(logic, (module as ArrayMap).mapped)) {
      return _primitive(module, logic);
    }
    if (module is FlipFlop &&
        identical(logic, (module as FlipFlop).q) &&
        (classes?.arrayDimensions.containsKey(logic) ?? false)) {
      return _flopState(module as FlipFlop);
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
      final wholeSource = _wholeStructureSource(logic);
      if (wholeSource != null) {
        _unify(logic, wholeSource);
        return _expr(wholeSource);
      }
      _rejectArrayUnrolling(logic);
      _layout(logic);
      return _concat(logic.elements.map(_expr).toList().reversed);
    }
    throw LeanSynthesisException(
        'Signal ${logic.name} in ${module.definitionName} has no driver.');
  }

  /// If [logic] lies within an input port structure of this module, the
  /// slice of that port it occupies; otherwise `null`.
  String? _sliceOfInputPort(Logic logic) {
    var ancestor = logic.parentStructure;
    while (ancestor != null) {
      if (_inputNames.containsKey(ancestor)) {
        final offset = _offsetFromAncestor(ancestor, logic);
        if (classes?.declaration == null) {
          _concretize(logic);
        }
        return _extractField(_expr(ancestor), offset, logic);
      }
      ancestor = ancestor.parentStructure;
    }
    return null;
  }

  LeanWidthExpr _offsetFromAncestor(LogicStructure ancestor, Logic logic) {
    if (identical(ancestor, logic)) {
      return const LeanWidthExpr.constant(0);
    }
    final dimensions = classes?.arrayDimensions[ancestor];
    if (dimensions != null && ancestor is TypedLogicArray<Logic, Object?>) {
      var element = logic;
      final elements = ancestor.arrayElements;
      while (!elements.any((e) => identical(e, element))) {
        final parent = element.parentStructure;
        if (parent == null || identical(element, ancestor)) {
          throw LeanSynthesisException(
              '${logic.name} is not an array element of ${ancestor.name}.');
        }
        element = parent;
      }
      final indices = classes!.declaration!.arrayIndices[element];
      if (indices == null) {
        _rejectArrayUnrolling(ancestor);
        throw LeanSynthesisException(
            'Missing symbolic array index for ${element.name}.');
      }
      if (indices.length != dimensions.length) {
        throw LeanSynthesisException(
            'Symbolic array index rank does not match ${ancestor.name}.');
      }
      var position = elements.indexOf(element);
      var offset = const LeanWidthExpr.constant(0);
      var stride = _widthExpr(element);
      for (var axis = dimensions.length - 1; axis >= 0; axis--) {
        final size = ancestor.dimensions[axis];
        if (indices[axis].evaluate(classes!.declaration!.values) !=
            BigInt.from(position % size)) {
          throw LeanSynthesisException(
              'Symbolic array index $axis does not match ${element.name}.');
        }
        _regionConstraints.add(indices[axis].lt(dimensions[axis]));
        position ~/= size;
        offset = indices[axis] * stride + offset;
        stride = dimensions[axis] * stride;
      }
      _usedArrayIndices.add(element);
      return offset +
          (identical(element, logic)
              ? const LeanWidthExpr.constant(0)
              : _offsetFromAncestor(element as LogicStructure, logic));
    }
    var child = logic;
    while (!identical(child.parentStructure, ancestor)) {
      final parent = child.parentStructure;
      if (parent == null) {
        throw LeanSynthesisException(
            '${logic.name} is not inside ${ancestor.name}.');
      }
      child = parent;
    }
    return _offsetWithin(ancestor, child) +
        (identical(child, logic)
            ? const LeanWidthExpr.constant(0)
            : _offsetFromAncestor(child as LogicStructure, logic));
  }

  LeanWidthExpr _offsetWithin(LogicStructure parent, Logic child) {
    _rejectArrayUnrolling(parent);
    var offset = const LeanWidthExpr.constant(0);
    for (final element in parent.elements) {
      if (identical(element, child)) {
        return offset;
      }
      offset = offset + _widthExpr(element);
    }
    throw LeanSynthesisException(
        '${child.name} is not an element of ${parent.name}.');
  }

  /// The term for the value driven into a submodule input [port].
  String _arg(Logic port) {
    final ownInput = _inputNames[port];
    if (ownInput != null) {
      return ownInput;
    }
    final src = port.srcConnection;
    if (src != null) {
      // Resolve child array signatures before deriving their consumer layout.
      final arraySource = port is TypedLogicArray<Logic, Object?> &&
              classes?.declaration != null
          ? _expr(src)
          : null;
      _unify(port, src);
      final term = arraySource ?? _expr(src);
      final width = _childPortWidths[port];
      return width == null || width.lean == _w(src)
          ? term
          : _transport(term, width.lean);
    }
    if (port is LogicStructure) {
      final wholeSource = _wholeStructureSource(port);
      if (wholeSource != null) {
        final source = _expr(wholeSource);
        _unify(port, wholeSource);
        final width = _childPortWidths[port];
        return width == null || width.lean == _w(wholeSource)
            ? source
            : _transport(source, width.lean);
      }
      _rejectArrayUnrolling(port);
      _layout(port);
      final term = _concat(port.elements.map(_arg).toList().reversed);
      return _bind(
          port.name,
          classes?.declaration != null &&
                  classes!.frozen &&
                  classes!.needsTransport(port)
              ? _transport(term, _w(port))
              : term);
    }
    throw LeanSynthesisException('Input ${port.name} of'
        ' ${port.parentModule?.definitionName} is undriven.');
  }

  /// Recognize a complete, order-preserving structural wire, not a prefix or
  /// a seed-sized permutation. Scalar aliases are checked by identity.
  LogicStructure? _wholeStructureSource(LogicStructure target) {
    if (target is! TypedLogicArray<Logic, Object?> ||
        (classes?.arrayDimensions.isEmpty ?? true)) {
      return null;
    }
    final leaves = target.leafElements;
    if (leaves.isEmpty) {
      return null;
    }
    var candidate = leaves.first.srcConnection?.parentStructure;
    while (candidate != null) {
      final sourceLeaves = candidate.leafElements;
      final sameBoundary = candidate is TypedLogicArray<Logic, Object?> &&
          target.dimensions.length == candidate.dimensions.length &&
          (target.arrayElements.first is TypedLogicArray<Logic, Object?>) ==
              (candidate.arrayElements.first
                  is TypedLogicArray<Logic, Object?>);
      if (sameBoundary &&
          sourceLeaves.length == leaves.length &&
          Iterable<int>.generate(leaves.length).every(
              (i) => identical(leaves[i].srcConnection, sourceLeaves[i]))) {
        return candidate;
      }
      candidate = candidate.parentStructure;
    }
    return null;
  }

  void _rejectArrayUnrolling(LogicStructure array) {
    if (classes?.arrayDimensions.containsKey(array) ?? false) {
      throw LeanSynthesisException(
          'Element access or rewiring of symbolic array ${array.name} '
          'would unroll its seed shape; use whole-array operations or '
          'declare arrayIndices for element reads.');
    }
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

  String _arrayTranspose(LogicStructure target, LogicStructure source) {
    final dimensions = classes!.arrayDimensions[source];
    final targetDimensions = classes!.arrayDimensions[target];
    if (source is! TypedLogicArray<Logic, Object?> ||
        target is! TypedLogicArray<Logic, Object?> ||
        source.dimensions.length != 2 ||
        target.dimensions.length != 2 ||
        dimensions == null ||
        targetDimensions == null ||
        dimensions.length != 2 ||
        targetDimensions.length != 2) {
      throw LeanSynthesisException(
          'Symbolic transpose requires rank-two arrays '
          'with annotated dimensions.');
    }
    if (targetDimensions[0].equalityKey != dimensions[1].equalityKey ||
        targetDimensions[1].equalityKey != dimensions[0].equalityKey ||
        target.dimensions[0] != source.dimensions[1] ||
        target.dimensions[1] != source.dimensions[0]) {
      throw LeanSynthesisException(
          'Symbolic transpose requires swapped dimensions, not seed equality.');
    }
    final rows = source.dimensions[0];
    final cols = source.dimensions[1];
    for (var r = 0; r < rows; r++) {
      for (var c = 0; c < cols; c++) {
        final from = source.arrayElements[r * cols + c];
        final to = target.arrayElements[c * rows + r];
        final sources = from is LogicStructure ? from.leafElements : [from];
        final targets = to is LogicStructure ? to.leafElements : [to];
        if (sources.length != targets.length) {
          throw LeanSynthesisException(
              'Symbolic transpose element layout mismatch.');
        }
        for (var field = 0; field < sources.length; field++) {
          var current = targets[field];
          final seen = Set<Logic>.identity();
          while (!identical(current, sources[field]) && seen.add(current)) {
            final next = current.srcConnection;
            if (next == null) {
              break;
            }
            current = next;
          }
          if (!identical(current, sources[field])) {
            throw LeanSynthesisException(
                'Symbolic transpose has incorrect element wiring.');
          }
          _unify(targets[field], sources[field]);
        }
      }
    }
    _usedArrayTransposes.add(target);
    _layout(source);
    _layout(target);
    final packed = _expr(source);
    final width = _w(source.arrayElements.first);
    _imports.add('Rohd.Spec.ArrayTranspose');
    final input = _transport(
        packed, '(${dimensions[0].lean} * (${dimensions[1].lean} * $width))');
    return _transport(
        'Rohd.Spec.transposeFields${_x ? 'Four' : ''} '
        '(w := $width) ${dimensions[0].lean} ${dimensions[1].lean} ($input)',
        _w(target));
  }

  String _arrayPermutation(
      LogicStructure target, LeanArrayPermutation permutation) {
    final source = permutation.source;
    final declaration = classes!.declaration!;
    final dimensions = classes!.arrayDimensions[source];
    final targetDimensions = classes!.arrayDimensions[target];
    if (declaration.values.containsKey('index') ||
        declaration.arrayTransposes.containsKey(target) ||
        source is! TypedLogicArray<Logic, Object?> ||
        target is! TypedLogicArray<Logic, Object?> ||
        identical(source, target) ||
        dimensions == null ||
        targetDimensions == null) {
      throw LeanSynthesisException(
          'Array permutations require distinct annotated arrays, no '
          'conflicting transpose and no module parameter named index.');
    }
    final count = _arrayCardinality(dimensions);
    final targetCount = _arrayCardinality(targetDimensions);
    if (count.equalityKey != targetCount.equalityKey ||
        source.arrayElements.length != target.arrayElements.length) {
      throw LeanSynthesisException(
          'Array permutation cardinalities must agree symbolically.');
    }
    final size = source.arrayElements.length;
    for (var index = 0; index < size; index++) {
      final values = {...declaration.values, 'index': index};
      final from = permutation.forward.evaluate(values);
      final back = permutation.backward.evaluate(values);
      if (from < BigInt.zero ||
          from >= BigInt.from(size) ||
          back < BigInt.zero ||
          back >= BigInt.from(size) ||
          permutation.backward.evaluate({...values, 'index': from.toInt()}) !=
              BigInt.from(index) ||
          permutation.forward.evaluate({...values, 'index': back.toInt()}) !=
              BigInt.from(index)) {
        throw LeanSynthesisException(
            'Configured array permutation is not a bounded bijection.');
      }
      final sources = _leaves(source.arrayElements[from.toInt()]).toList();
      final targets = _leaves(target.arrayElements[index]).toList();
      if (sources.length != targets.length) {
        throw LeanSynthesisException(
            'Array permutation element layout mismatch.');
      }
      for (var field = 0; field < sources.length; field++) {
        if (!_isWireFrom(targets[field], sources[field])) {
          throw LeanSynthesisException(
              'Array permutation has incorrect element wiring.');
        }
        _unify(targets[field], sources[field]);
      }
    }
    _usedArrayPermutations.add(target);
    _layout(source);
    _layout(target);
    final width = _w(source.arrayElements.first);
    if (_widthExpr(source.arrayElements.first).equalityKey !=
        _widthExpr(target.arrayElements.first).equalityKey) {
      throw LeanSynthesisException(
          'Array permutation element widths must agree symbolically.');
    }
    _imports.add('Rohd.Spec.ArrayPermutation');
    final term = 'Rohd.Spec.ArrayPermutation.ofNat ${count.lean}'
        ' (fun index => ${permutation.forward.lean})'
        ' (fun index => ${permutation.backward.lean})'
        ' (by ${permutation.proof})';
    final input = _transport(_expr(source), '(${count.lean} * $width)');
    return _transport(
        'Rohd.Spec.permuteFields${_x ? 'Four' : ''}'
        ' (w := $width) ($term) ($input)',
        _w(target));
  }

  static LeanWidthExpr _arrayCardinality(List<LeanWidthExpr> dimensions) =>
      dimensions.isEmpty
          ? const LeanWidthExpr.constant(1)
          : dimensions.reduce((a, b) => a * b);

  static bool _isWireFrom(Logic target, Logic source) {
    var current = target;
    final seen = Set<Logic>.identity();
    while (seen.add(current)) {
      if (identical(current, source)) {
        return true;
      }
      final next = current.srcConnection;
      if (next == null) {
        return false;
      }
      current = next;
    }
    return false;
  }

  static bool _isStructureWireFrom(Logic target, Logic source) {
    final targets = _leaves(target).toList();
    final sources = _leaves(source).toList();
    return targets.length == sources.length &&
        targets.indexed
            .every((entry) => _isWireFrom(entry.$2, sources[entry.$1]));
  }

  String _arrayRegisterBank(LogicStructure target, LeanArrayRegisterBank bank) {
    final declaration = classes!.declaration!;
    if (!_x ||
        !synth.eventDriven ||
        !module.outputs.values.contains(target) ||
        declaration.arrayPermutations.containsKey(target) ||
        declaration.arrayTransposes.containsKey(target)) {
      throw LeanSynthesisException(
          'Array register banks require an unambiguous output annotation '
          'and fourState: true, eventDriven: true.');
    }
    if (!module.inputs.values.contains(bank.clocks) ||
        !module.inputs.values.contains(bank.resets)) {
      throw LeanSynthesisException(
          'Array register banks require direct clock/reset input arrays.');
    }
    final arrays = [
      target,
      bank.data,
      bank.resetValues,
      bank.clocks,
      bank.enables,
      bank.resets
    ];
    if (arrays.any((array) =>
        array is! TypedLogicArray<Logic, Object?> ||
        classes!.arrayDimensions[array] == null)) {
      throw LeanSynthesisException(
          'Array register banks require annotated payload/control arrays.');
    }
    final typed = arrays.cast<TypedLogicArray<Logic, Object?>>();
    final data = typed[1];
    final resetValues = typed[2];
    final clocks = typed[3];
    final enables = typed[4];
    final resets = typed[5];
    LeanWidthExpr cardinality(LogicStructure array) =>
        _arrayCardinality(classes!.arrayDimensions[array]!);
    final count = cardinality(data);
    if (typed.any((array) =>
            array.arrayElements.length != data.arrayElements.length ||
            cardinality(array).equalityKey != count.equalityKey) ||
        typed.skip(3).any((array) => array.elementWidth != 1)) {
      throw LeanSynthesisException(
          'Array register bank controls must have one bit per payload '
          'and symbolically matching cardinalities.');
    }
    final registers = module.subModules.whereType<FlipFlop>().toList();
    final used = Set<FlipFlop>.identity();
    for (final (index, output) in typed[0].arrayElements.indexed) {
      final matches = registers
          .where((register) => _isStructureWireFrom(output, register.q))
          .toList();
      if (matches.length != 1 || !used.add(matches.single)) {
        throw LeanSynthesisException(
            'Each array bank element requires its own direct child flop.');
      }
      final register = matches.single;
      final reset = _namedInput(register, 'reset');
      var resetMatches =
          reset != null && _isWireFrom(reset, resets.arrayElements[index]);
      if (bank.activeLow && reset != null) {
        var source = reset;
        final seen = Set<Logic>.identity();
        while (source.srcConnection != null && seen.add(source)) {
          source = source.srcConnection!;
        }
        final owner = source.parentModule;
        resetMatches = owner is NotGate &&
            identical(source, owner.out) &&
            _isWireFrom(
                owner.inputs.values.single, resets.arrayElements[index]);
      }
      final enable = _namedInput(register, 'en');
      final resetValue = _namedInput(register, 'resetValue');
      if (register.asyncReset != bank.asyncReset ||
          !resetMatches ||
          enable == null ||
          resetValue == null ||
          !_isWireFrom(
              _requiredInput(register, 'clk'), clocks.arrayElements[index]) ||
          !_isWireFrom(enable, enables.arrayElements[index]) ||
          !_isStructureWireFrom(
              _requiredInput(register, 'd'), data.arrayElements[index]) ||
          !_isStructureWireFrom(resetValue, resetValues.arrayElements[index])) {
        throw LeanSynthesisException(
            'Array register bank clock/reset/enable/payload wiring mismatch.');
      }
    }
    _unify(target, data);
    _unify(target, resetValues);
    arrays.forEach(_layout);
    if (typed.skip(3).any((array) =>
        _widthExpr(array.arrayElements.first).equalityKey !=
        const LeanWidthExpr.constant(1).equalityKey)) {
      throw LeanSynthesisException(
          'Array register bank controls must remain symbolically one-bit.');
    }
    _usedArrayRegisterBanks.add(target);
    _imports.add('Rohd.Spec.ArrayEventBank');
    final width = _w(data.arrayElements.first);
    final packedWidth = '(${count.lean} * $width)';
    final state = _scope.unique('bank_${target.name}');
    final previousClocks = _scope.unique('previous_${target.name}_clocks');
    final previousResets = _scope.unique('previous_${target.name}_resets');
    _stateFields.addAll([
      _Field(state, _ty(_w(target)), initial: _initial(target)),
      _Field(previousClocks, _ty(count.lean),
          initial: _known(BigInt.zero, count.lean)),
      _Field(previousResets, _ty(count.lean),
          initial: _known(BigInt.zero, count.lean))
    ]);
    _stateElementOf.addAll({
      state: target,
      previousClocks: bank.clocks,
      previousResets: bank.resets
    });
    final next = _bind(
        'bankNext',
        'Rohd.Spec.ArrayEventBank.next ${bank.asyncReset} ${bank.activeLow}'
            ' (w := $width)'
            ' ⟨s.$previousClocks, s.$previousResets,'
            ' ${_transport('s.$state', packedWidth)}⟩'
            ' ⟨${_transport(_expr(bank.clocks), count.lean)},'
            ' ${_transport(_expr(bank.resets), count.lean)},'
            ' ${_transport(_expr(bank.enables), count.lean)},'
            ' ${_transport(_expr(bank.data), packedWidth)},'
            ' ${_transport(_expr(bank.resetValues), packedWidth)}⟩');
    _nextState[state] = _transport('$next.data', _w(target));
    _nextState[previousClocks] = '$next.clocks';
    _nextState[previousResets] = '$next.resets';
    return 's.$state';
  }

  String _extract(String atom, int offset, int width) => _x
      ? 'Rohd.LV.extract $offset $width $atom'
      : "BitVec.extractLsb' $offset $width $atom";

  String _extractField(String atom, LeanWidthExpr offset, Logic field) =>
      classes?.declaration != null
          ? "${_x ? 'Rohd.LV.extract' : "BitVec.extractLsb'"} "
              '${offset.lean} ${_w(field)} $atom'
          : _extract(atom, offset.evaluate(const {}).toInt(), field.width);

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
    final offset = _offsetFromAncestor(port as LogicStructure, out);
    if (classes?.declaration == null) {
      _concretize(port);
      _concretize(out);
    }
    return _extractField(portExpr, offset, out);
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
      if (!LeanSynthesizer.isSequential(_of(sub))) {
        result = '$inst.$field';
      } else if (_mooreOutputsOf(_of(sub)).contains(portName)) {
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
      if (synth.parameterization != null) {
        _ensureAnalyzed(sub);
        if (synth._signatures[sub]?.declaration != null) {
          throw LeanSynthesisException(
              'Declare the parent parameters of child ${sub.name}.');
        }
      }
      return '';
    }
    _ensureAnalyzed(sub);
    final signature = synth._signatures[sub];
    if (signature == null) {
      [...sub.inputs.values, ...sub.outputs.values].forEach(_concretize);
      return '';
    }
    final childDeclaration = signature.declaration;
    if (childDeclaration != null) {
      final arguments = classes!.declaration?.children[sub];
      if (arguments == null ||
          arguments.length != childDeclaration.values.length ||
          !arguments.keys.toSet().containsAll(childDeclaration.values.keys)) {
        throw LeanSynthesisException(
            'Declare every symbolic argument of child ${sub.name}.');
      }
      for (final parameter in childDeclaration.values.entries) {
        if (arguments[parameter.key]!.evaluate(classes!.declaration!.values) !=
            BigInt.from(parameter.value)) {
          throw LeanSynthesisException(
              'Incorrect child parameter ${sub.name}.${parameter.key}.');
        }
      }
      for (final entry in signature.expressions.entries) {
        final width = entry.value.substitute(arguments);
        _childPortWidths[entry.key] = width;
        classes!.declare(entry.key, width);
      }
      for (final entry in childDeclaration.arrayDimensions.entries) {
        classes!.declareDimensions(entry.key,
            entry.value.map((d) => d.substitute(arguments)).toList());
      }
      _regionConstraints
          .addAll(signature.constraints.map((c) => c.substitute(arguments)));
      requiresValidity |= signature.requiresValidity;
      _namedChildArguments[sub] = [
        for (final name in childDeclaration.values.keys)
          ' ($name := ${arguments[name]!.lean})'
      ].join();
      return childDeclaration.values.keys
          .map((name) => ' ${arguments[name]!.lean}')
          .join();
    }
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

  String _childValidity(Module sub) {
    if (!(synth._signatures[sub]?.requiresValidity ?? false)) {
      return '';
    }
    final type = _typeOf(sub);
    return ' (by have := $_validName; '
        'simp only [$selfName.Valid, $type.Valid] at *; omega)';
  }

  String _instantiate(Module sub) {
    final existing = _instanceOf[sub];
    if (existing != null) {
      return existing;
    }
    final type = _typeOf(sub);
    _imports.add('${synth.generatedModulePrefix}.$type');
    // What is replaced is named for its place and not for what it is, so
    // that the definition is the same whatever module is there.
    final name = _scope.unique(standIns.containsKey(sub)
        ? 'opened${_replaced++}'
        : _sanitize(sub.uniqueInstanceName));
    _instanceOf[sub] = name;
    final typeArgs = _applySignature(sub);
    if (LeanSynthesizer.isSequential(_of(sub))) {
      _scope.unique('${name}_m');
      _ensureAnalyzed(_of(sub));
      if (synth._undecided[_of(sub)]?.contains('State') ?? false) {
        _undecided.add('$type.State$typeArgs');
      }
      _stateElementOf[name] = _of(sub);
      _stateFields
          .add(_Field(name, '$type.State$typeArgs', initial: '$type.init'));
      _lets.add(_Let(
          'let ${name}_m := $type.moore'
          '${_namedChildArguments[sub] ?? ''}${_childValidity(sub)} s.$name',
          inputDependent: false));
      _nextState[name] = '$name.next';
    } else {
      final args = _inputsOf(sub).values.map(_arg).map((a) => ' $a').join();
      final dependent = _dependsOnInputs(args);
      _lets.add(_Let(
          'let $name := $type${_namedChildArguments[sub] ?? ''}'
          '${_childValidity(sub)}$args',
          inputDependent: dependent));
      if (dependent) {
        _support[name] = _supportOf(args);
      }
    }
    return name;
  }

  /// The module whose definition is at [sub]: [sub], or what is put in
  /// its place.
  Module _of(Module sub) => standIns[sub]?.reference ?? sub;

  /// The name of the definition at [sub].
  String _typeOf(Module sub) => standIns[sub]?.name ?? typeOf(sub);

  /// The inputs of [sub] in the order that the definition at [sub] takes
  /// them, by name.
  Map<String, Logic> _inputsOf(Module sub) {
    final reference = standIns[sub]?.reference;
    return reference == null
        ? sub.inputs
        : {for (final name in reference.inputs.keys) name: sub.inputs[name]!};
  }

  bool _needsCycle(Module sub) =>
      LeanSynthesizer.isSequential(_of(sub)) && !_cycleEmitted.contains(sub);

  /// Emits the `cycle` evaluation of sequential child [sub], which requires
  /// its current-cycle inputs; used for Mealy outputs and the next state.
  void _emitCycle(Module sub) {
    if (_cycleEmitted.contains(sub) || !_cycleInProgress.add(sub)) {
      return;
    }
    final name = _instanceOf[sub]!;
    final type = _typeOf(sub);
    final args = {
      for (final input in _inputsOf(sub).entries) input.key: _arg(input.value)
    };
    _cycleInProgress.remove(sub);
    _cycleEmitted.add(sub);
    final applied = args.values.map((a) => ' $a').join();
    _lets.add(_Let(
        'let $name := $type.cycle${_namedChildArguments[sub] ?? ''}'
        '${_childValidity(sub)} s.$name$applied',
        inputDependent: true));
    _support[name] = _supportOf(args.values.join(' '));
    _outputSupportOf(_of(sub)).forEach((output, inputs) {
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
    final support = _outputSupportOf(_of(sub))[portName]!;
    final args = [
      for (final input in _inputsOf(sub).entries)
        if (support.contains(input.key))
          _arg(input.value)
        else
          _known(BigInt.zero, _w(input.value))
    ];
    final applied = args.map((a) => ' $a').join();
    final field = _sanitize(portName);
    return _bind(
        '${name}_$portName',
        '(${_typeOf(sub)}.cycle${_namedChildArguments[sub] ?? ''}'
            '${_childValidity(sub)} s.$name$applied).out.$field');
  }

  /// Whether an input of [sub] that its output [port] does not depend on is
  /// itself computed from [port], which evaluating the whole `cycle` to
  /// obtain [port] would mistake for a combinational loop.
  bool _feedsBack(Module sub, Logic port) {
    final support = _outputSupportOf(_of(sub))[_portName(sub, port)]!;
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
        return asynchronous &&
            !(synth.eventDriven && _x) &&
            any(owner.inputs.values);
      }
      if (LeanSynthesizer.isInlinedPrimitive(owner) ||
          !LeanSynthesizer.isSequential(_of(owner))) {
        return any(owner.inputs.values);
      }
      final support = _outputSupportOf(_of(owner))[_portName(owner, port)]!;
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
    final resetValuePort = _namedInput(flop, 'resetValue');
    final dynamicReset =
        resetValuePort != null && !_isConstantDriven(resetValuePort);
    if (dynamicReset && !synth.eventDriven) {
      throw LeanSynthesisException('Flip-flop ${flop.name} in '
          '${module.definitionName} has a non-constant asynchronous reset '
          'value; use eventDriven: true to model its capture history.');
    }
    if (synth.eventDriven && (_x || dynamicReset)) {
      return 's.$name';
    }
    return _bind(name,
        _select(_isTrue(_control(reset)), _flopResetValue(flop), 's.$name'));
  }

  /// The reset value of [flop], including a dynamically driven reset port.
  String _flopResetValue(FlipFlop flop) {
    final port = _namedInput(flop, 'resetValue');
    if (port != null) {
      _unify(port, flop.q);
      return _arg(port);
    }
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
      next = _bind('${flop.name}_rst',
          _select(_isTrue(_control(reset)), _flopResetValue(flop), next));
    }
    if (synth.eventDriven) {
      final clock = clk ??
          (throw LeanSynthesisException(
              'Flip-flop ${flop.name} has no clock.'));
      final edges = [
        _eventEdge(clock, isPosedge: true),
        if (flop.asyncReset && reset != null)
          _eventEdge(reset, isPosedge: true, isReset: true)
      ].join(_x ? ' || ' : ' ∨ ');
      next = _bind(flop.name, _select(edges, next, current));
    }
    return next;
  }

  String _eventEdge(Logic trigger,
      {required bool isPosedge, bool isReset = false}) {
    var input = trigger;
    Logic? expression;
    final seen = Set<Logic>.identity();
    while (!_inputNames.containsKey(input)) {
      final source = input.srcConnection;
      if (seen.add(input)) {
        if (source != null) {
          input = source;
          continue;
        }
        final owner = input.parentModule;
        if (isReset && owner is NotGate && identical(input, owner.out)) {
          expression ??= input;
          input = owner.inputs.values.single;
          continue;
        }
      }
      throw LeanSynthesisException('Event trigger ${trigger.name} must '
          'connect directly to an input of ${module.definitionName}'
          '${isReset ? ', optionally through reset inversion' : ''}.');
    }
    _concretize(input);
    final signal = expression ?? input;
    final value = _expr(signal);
    final previous = _triggerHistory.putIfAbsent(signal, () {
      final name = _scope.unique('previous_${_inputNames[input]}'
          '${expression == null ? '' : '_inverted'}');
      _stateFields
          .add(_Field(name, _ty('1'), initial: _known(BigInt.zero, '1')));
      _stateElementOf[name] = signal;
      _nextState[name] = value;
      return name;
    });
    if (_x) {
      return 'Rohd.LV.edge $isPosedge s.$previous $value';
    }
    final before = isPosedge ? 0 : 1;
    final after = isPosedge ? 1 : 0;
    return '(s.$previous = $before#1 ∧ $value = $after#1)';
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
      _layout(port);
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
      if (portLeaves.length > 1 && classes?.declaration == null) {
        _concretize(receiverLeaf);
      } else {
        _unify(portLeaf, receiverLeaf);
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
      if (!synth.eventDriven &&
          always.triggerEdges.length >
              (always.asynchronousResetPortName != null ? 2 : 1)) {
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
    if (always.asynchronousResetPortName == null) {
      return state;
    }
    return _asyncVisible[receiver] ??=
        _asynchronouslyReset(always, receiver, state);
  }

  /// The cycle-visible reset value, or unmasked [state] when event history
  /// is required, after validating the asynchronous reset of [receiver].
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
    final dynamicReset = !drivers.every(_isConstantDriven);
    if (dynamicReset && !synth.eventDriven) {
      throw LeanSynthesisException('${receiver.name} in '
          '${module.definitionName} has a non-constant asynchronous reset '
          'value; use eventDriven: true to model its capture history.');
    }
    if (synth.eventDriven && (_x || dynamicReset)) {
      return state;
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
    final edges = synth.eventDriven
        ? always.triggerEdges.map((edge) {
            final trigger = always.inputs[edge.portName] ??
                (throw LeanSynthesisException(
                    'Missing event trigger ${edge.portName}.'));
            return _eventEdge(trigger,
                isPosedge: edge.isPosedge,
                isReset: edge.portName == always.asynchronousResetPortName);
          }).join(_x ? ' || ' : ' ∨ ')
        : '';
    if (synth.eventDriven && edges.isEmpty) {
      throw LeanSynthesisException(
          'Sequential ${always.name} has no event triggers.');
    }
    for (final r in _receiverLeaves(always)) {
      final current = 's.${_seqStateName[r]!}';
      final next = _slice(always.conditionals, r, current) ?? current;
      _nextState[_seqStateName[r]!] = synth.eventDriven
          ? _bind(r.name, _select(edges, next, current))
          : next;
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
      if (classes?.declaration != null) {
        _unify(receiver, c.driver);
      } else {
        _concretize(receiver);
        _concretize(c.driver);
      }
      var offset = const LeanWidthExpr.constant(0);
      for (final leaf in receiver.leafElements) {
        if (identical(leaf, target)) {
          if (classes?.declaration == null) {
            _concretize(leaf);
          }
          return _bind(leaf.name, _extractField(_expr(c.driver), offset, leaf));
        }
        offset = offset + _widthExpr(leaf);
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
          final pattern = c is CaseZ
              ? classes?.declaration?.caseZPatterns[item.value]
              : null;
          if (pattern != null) {
            classes!.declare(item.value, pattern.width);
          }
          if (_x &&
              classes?.declaration != null &&
              (c is! CaseZ || pattern != null)) {
            _unify(c.expression, item.value);
          } else {
            _concretize(c.expression);
            _concretize(item.value);
          }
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
    final pattern = classes?.declaration?.caseZPatterns[value];
    if (pattern != null) {
      if (!_x) {
        throw LeanSynthesisException(
            'Symbolic CaseZ patterns require fourState: true.');
      }
      if (!pattern.matches(v, classes!.declaration!.values)) {
        throw LeanSynthesisException(
            'Symbolic CaseZ pattern does not match the width and rails '
            'of ${value.name}.');
      }
      _usedCaseZPatterns.add(value);
      _regionConstraints.addAll(pattern.width.requirements);
      return 'Rohd.LV.matchZ $subject (${pattern.lean})';
    }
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
      m is XorUnary ||
      m is IndexGate ||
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
    final independent =
        m is RShift || m is ARShift || m is LShift || m is IndexGate;
    final operands = independent ? [inputs.first] : inputs;
    for (final operand in operands.skip(1)) {
      _unify(operands.first, operand);
    }
    final isFlag = m is AndUnary ||
        m is OrUnary ||
        m is XorUnary ||
        m is IndexGate ||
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
    if (m is ArrayMap) {
      return _arrayMap(m, port);
    }
    if (m is ArrayIndex) {
      if (!_x && !synth.invalidConstantsAsZero) {
        throw LeanSynthesisException(
            'ArrayIndex has an all-X invalid-index result; use fourState: '
            'true or explicitly opt into invalidConstantsAsZero: true.');
      }
      final array = m.input('array') as TypedLogicArray<Logic, Object?>;
      final a = _arg(array);
      final element = array.arrayElements.first;
      if (port is LogicStructure && element is LogicStructure) {
        for (final (i, leaf) in port.leafElements.indexed) {
          _unify(leaf, element.leafElements[i]);
        }
      }
      _layout(array);
      _layout(port);
      _unify(port, element);
      final dimensions = classes?.arrayDimensions[array];
      final matrix = m.inputs.containsKey('row');
      final perAxis = m.inputs.containsKey('axis0');
      final indices = [
        if (perAxis)
          for (var axis = 0; axis < array.dimensions.length; axis++)
            m.input('axis$axis')
        else if (matrix) ...[m.input('row'), m.input('column')] else
          m.input('index')
      ];
      final args = indices.map(_arg).toList();
      final count = dimensions == null
          ? LeanWidthExpr.constant(array.arrayElements.length)
          : dimensions.reduce((a, b) => a * b);
      final axes = matrix || perAxis
          ? dimensions ?? array.dimensions.map(LeanWidthExpr.constant).toList()
          : [count];
      if (classes?.declaration != null) {
        for (final (axis, index) in indices.indexed) {
          _regionConstraints.add(axes[axis]
              .le(const LeanWidthExpr.constant(2).pow(_widthExpr(index))));
        }
      } else {
        _concretize(array);
        _concretize(port);
      }
      _imports.add('Rohd.Spec.ArrayIndex');
      if (perAxis) {
        final coordinates = args.indexed.map((entry) {
          final (axis, index) = entry;
          final value = _x ? '($index).val' : '($index)';
          final known = _x ? '($index).known' : 'true';
          return '⟨${axes[axis].lean}, $value.toNat, $known⟩';
        }).join(', ');
        return 'Rohd.Spec.axesIndex${_x ? 'Four' : ''} '
            '(w := ${_w(port)}) [$coordinates] $a';
      }
      final function = matrix ? 'matrixIndex' : 'arrayIndex';
      return 'Rohd.Spec.$function${_x ? 'Four' : ''} '
          '(w := ${_w(port)}) ${axes.map((e) => e.lean).join(' ')}'
          ' $a ${args.join(' ')}';
    }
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
    final declaration = classes?.declaration;
    if (declaration != null &&
        (m is Concat || m is ReplicationOp || m is BusSubset)) {
      final inputs = m.inputs.values.toList();
      if (m is Concat) {
        classes!.derive(port, inputs.reversed.toList(),
            (widths) => widths.reduce((a, b) => a + b));
      } else if (m is ReplicationOp) {
        final count = declaration.replications[m] ??
            LeanWidthExpr.constant(port.width ~/ inputs.single.width);
        if (count.evaluate(declaration.values) !=
            BigInt.from(port.width ~/ inputs.single.width)) {
          throw LeanSynthesisException(
              'Replication count does not match ${m.name}.');
        }
        _usedReplications.add(m);
        classes!.derive(port, inputs, (widths) => widths.single * count);
        _regionConstraints.add(
            LeanWidthConstraint.less(const LeanWidthExpr.constant(0), count));
      } else {
        final slice = m as BusSubset;
        final reversed = slice.startIndex > slice.endIndex;
        final start = reversed ? slice.endIndex : slice.startIndex;
        final length = (slice.endIndex - slice.startIndex).abs() + 1;
        final bounds = declaration.slices[slice] ??
            LeanSlice(
                start: LeanWidthExpr.constant(start),
                length: LeanWidthExpr.constant(length),
                reversed: reversed);
        if (bounds.start.evaluate(declaration.values) != BigInt.from(start) ||
            bounds.length.evaluate(declaration.values) != BigInt.from(length) ||
            (length > 1 && bounds.reversed != reversed)) {
          throw LeanSynthesisException(
              'Slice bounds do not match ${slice.name}.');
        }
        _usedSlices.add(slice);
        classes!.derive(port, inputs, (_) => bounds.length);
        _regionConstraints.addAll([
          LeanWidthConstraint.less(
              const LeanWidthExpr.constant(0), bounds.length),
          LeanWidthConstraint.atMost(
              bounds.start + bounds.length, _widthExpr(inputs.single)),
        ]);
      }
      final args = inputs.map(_arg).toList();
      return _gate(m, port, args);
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
      if (synth.genericWidths || classes?.declaration != null) {
        final width = _w(m.inputs.values.single);
        return 'BitVec.ofBool ((List.range $width).foldl '
            '(fun acc i => acc ^^ BitVec.getLsbD $a i) false)';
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
      final bounds = classes?.declaration?.slices[m];
      if (bounds != null) {
        final slice = "${_x ? 'Rohd.LV.extract' : "BitVec.extractLsb'"} "
            '${bounds.start.lean} ${bounds.length.lean} $a';
        return bounds.reversed
            ? '${_x ? 'Rohd.LV' : 'BitVec'}.reverse ($slice)'
            : slice;
      }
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
      final count = classes?.declaration?.replications[m]?.lean ??
          '${port.width ~/ m.inputs.values.single.width}';
      return '${_x ? 'Rohd.LV' : 'BitVec'}.replicate $count ${args.single}';
    }
    if (m is IndexGate) {
      // Inputs are registered as the original, then the index.
      return 'BitVec.ofBool '
          '(BitVec.getLsbD ${args[0]} (BitVec.toNat ${args[1]}))';
    }
    throw LeanSynthesisException('Unsupported primitive ${m.runtimeType}.');
  }

  String _arrayMap(ArrayMap map, Logic port) {
    final array = map.input('array') as TypedLogicArray<Logic, Object?>;
    final kernels = map.elementModules;
    final sources = Map<Module, String>.identity();
    final dependencyIds = <String, int>{};
    final visiting = Set<Module>.identity();
    late final String Function(Module) dependencyType;
    String canonicalSource(Module kernel) {
      final cached = sources[kernel];
      if (cached != null) {
        return cached;
      }
      if (LeanSynthesizer.isSequential(kernel)) {
        throw LeanSynthesisException(
            'Symbolic ArrayMap requires stateless kernels throughout '
            'their hierarchy.');
      }
      if (!visiting.add(kernel)) {
        throw LeanSynthesisException(
            'Cyclic module dependency in symbolic ArrayMap kernel.');
      }
      final source = analyze(kernel, dependencyType, 'MapKernel', synth).source;
      visiting.remove(kernel);
      return sources[kernel] = source;
    }

    dependencyType = (child) {
      final source = canonicalSource(child);
      final id = dependencyIds.putIfAbsent(source, () => dependencyIds.length);
      return 'MapDependency$id';
    };
    String? canonical;
    String? arguments;
    for (final (i, kernel) in kernels.indexed) {
      final source = canonicalSource(kernel);
      final typeArgs = _applySignature(kernel);
      final named = _namedChildArguments[kernel] ?? typeArgs;
      if ((canonical != null && canonical != source) ||
          (arguments != null && arguments != named)) {
        throw LeanSynthesisException(
            'Symbolic ArrayMap requires identical kernels and child arguments '
            'at every element.');
      }
      canonical = source;
      arguments = named;
      final element = array.arrayElements[i];
      final input = kernel.inputs.values.single;
      final output = kernel.outputs.values.single;
      final a = element is LogicStructure ? element.leafElements : [element];
      final b = input is LogicStructure ? input.leafElements : [input];
      final c = output is LogicStructure ? output.leafElements : [output];
      for (var field = 0; field < a.length; field++) {
        _unify(a[field], b[field]);
        _unify(a[field], c[field]);
      }
      _unify(element, input);
      _unify(element, output);
      _layout(output);
    }
    _unify(array, port);
    final packed = _arg(array);
    final dimensions = classes?.arrayDimensions[array];
    final count = dimensions == null
        ? LeanWidthExpr.constant(array.arrayElements.length)
        : dimensions.reduce((a, b) => a * b);
    final elementWidth = _w(kernels.first.inputs.values.single);
    final width = '(${count.lean} * $elementWidth)';
    final type = _typeOf(kernels.first);
    _imports
      ..add('Rohd.Spec.ArrayMap')
      ..add('${synth.generatedModulePrefix}.$type');
    _instanceOf.putIfAbsent(
        kernels.first, () => _scope.unique('elementKernel'));
    final field = _sanitize(kernels.first.outputs.keys.single);
    final function = '(fun element => '
        '($type${_namedChildArguments[kernels.first] ?? ''}'
        '${_childValidity(kernels.first)} element).$field)';
    final input =
        classes?.declaration == null ? packed : _transport(packed, width);
    final mapped = 'Rohd.Spec.mapFields${_x ? 'Four' : ''} '
        '${count.lean} $function ($input)';
    return classes?.declaration == null ? mapped : _transport(mapped, _w(port));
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
