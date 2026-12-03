// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_checks.dart
// Utilities for checking generated Lean 4 models and proofs in tests.
//
// 2026 November 24
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';
import 'dart:io';

import 'package:rohd/rohd.dart';
import 'package:rohd/src/formal/lean_engine.dart';
import 'package:rohd/src/formal/lean_project.dart';
import 'package:rohd/src/utilities/simcompare.dart';
import 'package:test/test.dart';

/// The Lean project in which the checks of the package under test are made.
final LeanProject leanProject = LeanProject.locate();

/// The directory of [leanProject], in which Lean is run.
Directory get leanProjectDirectory => leanProject.directory;

/// Locates the `lake` executable, or returns `null` when Lean is unavailable.
///
/// Checks `ROHD_LAKE`, then `PATH`, then the default `elan` location.
String? findLake() {
  final override = Platform.environment['ROHD_LAKE'];
  if (override != null && File(override).existsSync()) {
    return override;
  }
  try {
    final probe = Process.runSync('lake', ['--version']);
    if (probe.exitCode == 0) {
      return 'lake';
    }
  } on ProcessException {
    // Fall through to the elan default.
  }
  final home = Platform.environment['HOME'];
  final elanLake = '$home/.elan/bin/lake';
  if (home != null && File(elanLake).existsSync()) {
    return elanLake;
  }
  return null;
}

/// One Lean process to which checks are added, with what it holds.
class _Worker {
  LeanSession? session;

  /// The definitions that the session's document already holds.
  final defined = <String, String>{};
  var _checksAdded = 0;
  Future<void> _turn = Future.value();

  /// How many additions have been asked for and are not finished.
  int waiting = 0;

  /// The running session, restarted to import [imports] if it does not.
  Future<LeanSession> _importing(String lake, Set<String> imports) async {
    final current = session;
    if (current != null && current.imports.containsAll(imports)) {
      return current;
    }
    // What a document imports is fixed when it is opened.
    final all = {...?current?.imports, ...imports};
    await close();
    // Lake prepares the libraries a document imports; let one test at a
    // time do so.
    final lockFile = File('${leanProjectDirectory.path}/.lake/rohd_test.lock')
      ..createSync(recursive: true);
    final lock = await lockFile.open(mode: FileMode.write);
    await lock.lock(FileLock.blockingExclusive);
    try {
      return session = await LeanSession.start(
          lake: lake,
          project: leanProjectDirectory,
          imports: all,
          preamble: LeanModel.checkOptions);
    } finally {
      await lock.unlock();
      await lock.close();
    }
  }

  Future<void> close() async {
    final ending = session;
    session = null;
    defined.clear();
    await ending?.close();
  }

  /// Adds the checks [sections] to the session after any given before,
  /// and completes with what Lean said about the definitions they share
  /// and then about each, and how long Lean took.
  ///
  /// With [limit], Lean is stopped if it takes longer: `abandoned` is then
  /// true and nothing is known of the checks.
  Future<
      ({
        List<LeanDiagnostic> shared,
        List<List<LeanDiagnostic>> each,
        Duration time,
        bool abandoned
      })> make(String lake, List<LeanSection> sections, {Duration? limit}) {
    waiting++;
    final result = _turn.then((_) async {
      final lean = await _importing(lake, {
        for (final section in sections) ...LeanModel.sectionImports(section)
      });
      final chunk = StringBuffer()
        ..write(LeanModel.sharedDeclarations(sections, defined));
      // The line of the addition at which each check begins.
      final starts = <int>[];
      for (final section in sections) {
        starts.add('\n'.allMatches(chunk.toString()).length);
        chunk.write(LeanModel.sectionBlock(section, 'Check${++_checksAdded}'));
      }
      final watch = Stopwatch()..start();
      final List<LeanDiagnostic> reported;
      try {
        final appended = lean.append(chunk.toString());
        reported = await (limit == null ? appended : appended.timeout(limit));
      } on TimeoutException {
        // Lean cannot be interrupted, so the process is ended, and with it
        // what it held.
        await close();
        return (
          shared: const <LeanDiagnostic>[],
          each: const <List<LeanDiagnostic>>[],
          time: watch.elapsed,
          abandoned: true
        );
      }
      final shared =
          reported.where((d) => d.line < starts.first && d.isError).toList();
      if (shared.isNotEmpty) {
        // The document is left without definitions that later checks
        // would take to be there.
        await close();
      }
      return (
        shared: shared,
        each: [
          for (final (index, start) in starts.indexed)
            [
              for (final d in reported)
                if (d.line >= start &&
                    (index + 1 == starts.length || d.line < starts[index + 1]))
                  d
            ]
        ],
        time: watch.elapsed,
        abandoned: false
      );
    }).whenComplete(() => waiting--);
    _turn = result.then<void>((_) {}, onError: (_) {});
    return result;
  }
}

/// The Lean processes that the checks of this test file share: a quarter
/// of the processors, at least one and at most eight, or the number in
/// `ROHD_LEAN_WORKERS`.
///
/// One process elaborates one thing at a time. More of them shorten the
/// wait for a large batch of checks, at the cost of elaborating in each the
/// definitions that checks given to different processes share, and of
/// competing with the test files that run at the same time.
final List<_Worker> _workers = List.generate(
    int.tryParse(Platform.environment['ROHD_LEAN_WORKERS'] ?? '') ??
        (Platform.numberOfProcessors ~/ 4).clamp(1, 8),
    (_) => _Worker());

LeanLedger? _ledgerInstance;

LeanLedger get _ledger => _ledgerInstance ??= LeanLedger(leanProject);

/// Ends the shared Lean processes and releases the current ledger without
/// deleting its records. Call it from `tearDownAll` in tests that share a
/// session across cases, or before changing the result store's root.
Future<void> closeLeanSession() async {
  await Future.wait([for (final worker in _workers) worker.close()]);
  _ledgerInstance = null;
}

/// Whether [LeanChecks.build] throws [LeanUnavailableException] in place
/// of skipping the test when a check must be made and Lean is not
/// installed, for a caller that has another way to check.
bool leanUnavailableThrows = false;

/// A check had to be made and Lean is not installed.
class LeanUnavailableException implements Exception {
  /// What could not be done.
  final String message;

  /// A check could not be made, as [message] says.
  LeanUnavailableException(this.message);

  @override
  String toString() => message;
}

/// What became of one check made by [LeanChecks.each]: whether Lean passed
/// it, or null if it was abandoned at the time limit; whether that was known
/// from the record without asking Lean; what Lean said against it; and how
/// long Lean took.
typedef LeanOutcome = ({
  String name,
  bool? passed,
  bool reused,
  String output,
  Duration time
});

/// A batch of generated Lean models with the checks (theorems and `#guard`
/// co-simulation tables) to make against them.
///
/// The checks of a test file are added to a few running Lean processes,
/// each of which elaborates a definition once and a check as it arrives;
/// see [LeanSession]. A check that has passed before, and is unchanged in every
/// respect, is not made again; see [LeanLedger].
class LeanChecks {
  final List<({LeanSection section, String name})> _sections = [];

  /// The text that [_standalone] gave for each section asked about.
  final Map<LeanSection, String> _standaloneTexts = {};

  /// The checks that Lean rejected in [build], with what it said.
  final List<({String text, String output})> _rejected = [];

  /// What became of each check in the last [build], in the order the
  /// checks were added: empty before one, and where Lean is not installed.
  ///
  /// Lean is given the checks of a build together, so the time of one that
  /// was made is an equal share of how long its process took over all it
  /// was given.
  List<LeanOutcome> outcomes = const [];

  /// How many checks have been added.
  int get length => _sections.length;

  /// Adds every check of [other], after those already added.
  void addAll(LeanChecks other) {
    _sections.addAll(other._sections);
    _standaloneTexts.addAll(other._standaloneTexts);
  }

  /// Adds [model] and the checks in [body], which is placed in a namespace
  /// of its own with `Rohd` and [opens] opened and [imports] imported.
  /// [suffix] names this set of checks in what is reported. List in
  /// [others] any further models that [body] relates [model] to.
  ///
  /// What the contracts of a model made by [LeanModel.abstracted] import
  /// and open is imported and opened too, since the model is unfolded to
  /// their terms.
  void add(LeanModel model, String body,
      {String suffix = 'Checks',
      List<LeanModel> others = const [],
      List<String> imports = const [],
      List<String> opens = const []}) {
    final contracts = [
      for (final each in [model, ...others])
        for (final opening in each.opened) opening.contract
    ];
    _sections.add((
      section: (
        model: model,
        others: others,
        body: body,
        imports: {...imports, for (final c in contracts) ...c.imports}.toList(),
        opens: {...opens, for (final c in contracts) ...c.opens}.toList()
      ),
      name: '${model.topName}_$suffix',
    ));
  }

  /// Adds what makes anything proved of [model], which was made by
  /// [LeanModel.abstracted], hold of the hardware it abstracts: that each
  /// submodule a contract stands for meets its contract, and that the
  /// hardware is then [model].
  ///
  /// The first is a check of the submodule alone and the second needs no
  /// search, so of a parent proved from contracts and tried with several
  /// submodules, only what is new is checked.
  /// With [kernelChecked], both the parent link and each child theorem
  /// must use only Lean's permitted standard axioms.
  void addContractChecks(LeanModel model, {bool kernelChecked = false}) {
    final link = '${model.abstracts!.topName}_is_${model.topName}';
    add(model.abstracts!,
        '${model.linkCheck}${kernelChecked ? '\n#kernel_checked $link\n' : ''}',
        suffix: 'Link', others: [model]);
    for (final obligation in model.contractObligations) {
      final theorem = '${obligation.model.topName}_meets_'
          '${LeanSynthesizer.sanitizeIdentifier(obligation.contract.name)}';
      final check = kernelChecked ? '\n#kernel_checked $theorem\n' : '';
      add(obligation.model, '${obligation.body}$check',
          others: obligation.others,
          suffix: 'Meets_${obligation.contract.name}',
          imports: obligation.contract.imports,
          opens: obligation.contract.opens);
    }
  }

  /// The Lean file that makes the check [section] by itself, which is what
  /// the ledger records.
  String _standalone(LeanSection section) =>
      _standaloneTexts.putIfAbsent(section, () {
        final contents = LeanModel.bundle('Check', [section]).contents;
        return '${_ledger.stampFor(contents)}\n$contents';
      });

  /// The exact stamped Lean text used by the ledger for each check, in
  /// the order the checks were added.
  List<String> get standaloneTexts =>
      [for (final entry in _sections) _standalone(entry.section)];

  /// The exact stamped Lean text used by the ledger for this single check.
  String get standaloneText => _standalone(_sections.single.section);

  /// Whether this previously prepared check is still recorded as passed
  /// under the current libraries and toolchain.
  static bool hasCurrentPass(String text) => _ledger.hasCurrentPass(text);

  /// What the record holds of each check, in the order the checks were
  /// added, without asking Lean: true if it passed, false if Lean rejected
  /// it, and null if it has not been made or was stopped at a time limit.
  List<bool?> get recorded => [
        for (final entry in _sections)
          switch (_ledger.lookup(_standalone(entry.section))) {
            null => null,
            final known =>
              _abandoned.hasMatch(known.output) ? null : known.passed,
          }
      ];

  static final _sorry = RegExp('declaration uses .sorry.');

  /// What is recorded of a check that [each] stopped at its time limit.
  static final _abandoned =
      RegExp(r'^Lean had not finished within (\d+) microseconds\.$');

  /// Makes every check that is not recorded as made, returning a nonzero
  /// exit code and what Lean said if any failed, or `null` when a check
  /// must be made and Lean is not installed.
  ///
  /// Lean is not needed for checks that are recorded, as those in the
  /// package's record of passed checks are in any checkout. When one must
  /// be made and Lean is missing, the calling test is skipped, or
  /// [LeanUnavailableException] is thrown while [leanUnavailableThrows] is
  /// set. With `ROHD_REQUIRE_LEAN=1` missing Lean is a failure whatever is
  /// recorded.
  Future<({int exitCode, String output})?> build() async {
    final lake = findLake();
    const missing = 'Lean (lake) executable not found.';
    if (lake == null && Platform.environment['ROHD_REQUIRE_LEAN'] == '1') {
      fail(missing);
    }
    _rejected.clear();
    final output = StringBuffer();
    final unmade =
        <({LeanSection section, String name, String text, int at})>[];
    final became = <int, LeanOutcome>{};
    for (final (at, entry) in _sections.indexed) {
      final text = _standalone(entry.section);
      final known = _ledger.lookup(text);
      // A check that was stopped for want of time has no result.
      if (known == null || _abandoned.hasMatch(known.output)) {
        unmade.add(
            (section: entry.section, name: entry.name, text: text, at: at));
        continue;
      }
      if (!known.passed) {
        output.writeln(known.output);
      }
      became[at] = (
        name: entry.name,
        passed: known.passed,
        reused: true,
        output: known.output,
        time: Duration.zero
      );
    }
    if (unmade.isNotEmpty && lake == null) {
      final reason = '$missing ${unmade.length} of ${_sections.length} '
          'checks are not recorded as passed.';
      if (leanUnavailableThrows) {
        throw LeanUnavailableException(reason);
      }
      markTestSkipped(reason);
      return null;
    }
    if (unmade.isNotEmpty && lake != null) {
      String said(LeanDiagnostic diagnostic, String where) =>
          '${diagnostic.isError ? 'error' : 'warning'}: $where: '
          '${diagnostic.message}';
      // Dealt out in turn, and made by every process at once.
      final count =
          unmade.length < _workers.length ? unmade.length : _workers.length;
      final shares = [
        for (var worker = 0; worker < count; worker++)
          [
            for (final (index, entry) in unmade.indexed)
              if (index % count == worker) entry
          ]
      ];
      final results = await Future.wait([
        for (final (worker, share) in shares.indexed)
          _workers[worker]
              .make(lake, [for (final entry in share) entry.section])
      ]);
      for (final (worker, share) in shares.indexed) {
        final result = results[worker];
        final shared =
            result.shared.map((d) => said(d, 'shared definitions')).join('\n');
        if (shared.isNotEmpty) {
          output.writeln(shared);
        }
        for (final (index, entry) in share.indexed) {
          final problems = [
            for (final d in result.each[index])
              if (d.isError || _sorry.hasMatch(d.message)) said(d, entry.name)
          ].join('\n');
          if (problems.isNotEmpty) {
            output.writeln(problems);
            _rejected.add((text: entry.text, output: problems));
          } else if (result.shared.isEmpty) {
            _ledger.record(entry.text);
          }
          became[entry.at] = (
            name: entry.name,
            passed: problems.isEmpty && shared.isEmpty,
            reused: false,
            output: problems.isEmpty ? shared : problems,
            time: result.time ~/ share.length
          );
        }
      }
    }
    outcomes = [for (var at = 0; at < _sections.length; at++) became[at]!];
    return (exitCode: output.isEmpty ? 0 : 1, output: output.toString());
  }

  /// Makes each check by itself and gives what became of it, in the order
  /// the checks were added, for a caller that reports results and is not a
  /// test of them. Lean must be installed, see [findLake], unless every
  /// check is recorded.
  ///
  /// What became of a check is recorded, and a check is not made again
  /// while its text is the same. With [limit], a check on which Lean spends
  /// longer is abandoned, and is tried again only when given at least twice
  /// as long. Without [recordRejections], a check that Lean rejects is made
  /// again the next time, as a test's is, so that a search which ran out of
  /// time on a busy machine is not taken to have failed for good.
  Future<List<LeanOutcome>> each(
      {Duration? limit, bool recordRejections = true}) {
    final lake = findLake();
    return Future.wait([
      for (final entry in _sections)
        () async {
          final text = _standalone(entry.section);
          final known = _ledger.lookup(text);
          if (known != null) {
            // What Lean made of this text it would make of it again. One
            // it was stopped on is tried again only with much more time.
            final stopped = _abandoned.firstMatch(known.output);
            if (stopped == null ||
                (limit != null &&
                    limit.inMicroseconds < 2 * int.parse(stopped.group(1)!))) {
              return (
                name: entry.name,
                passed: stopped != null ? null : known.passed,
                reused: true,
                output: known.output,
                time: Duration.zero
              );
            }
          }
          if (lake == null) {
            throw StateError('Lean (lake) executable not found.');
          }
          final worker =
              _workers.reduce((a, b) => b.waiting < a.waiting ? b : a);
          final result = await worker.make(lake, [entry.section], limit: limit);
          if (result.abandoned) {
            final output = 'Lean had not finished within '
                '${limit!.inMicroseconds} microseconds.';
            _ledger.record(text, rejection: output);
            return (
              name: entry.name,
              passed: null,
              reused: false,
              output: output,
              time: result.time
            );
          }
          final problems = [
            for (final d in [...result.shared, ...result.each.first])
              if (d.isError || _sorry.hasMatch(d.message)) d.message
          ].join('\n');
          if (problems.isEmpty || recordRejections) {
            _ledger.record(text, rejection: problems.isEmpty ? null : problems);
          }
          return (
            name: entry.name,
            passed: problems.isEmpty,
            reused: false,
            output: problems,
            time: result.time
          );
        }()
    ]);
  }

  /// Makes all checks, failing on any error or `sorry`.
  Future<void> run() async {
    final result = await build();
    if (result == null) {
      return;
    }
    expect(result.exitCode, 0, reason: result.output);
    expect(result.output, isNot(matches(_sorry)), reason: result.output);
  }

  /// Makes all checks, expecting Lean to reject them with an error
  /// mentioning [fragment].
  Future<void> expectRejected(String fragment) async {
    final result = await build();
    if (result == null) {
      return;
    }
    expect(result.exitCode, isNot(0), reason: result.output);
    expect(result.output, contains(fragment));
    // Recorded only now that the rejection is the one expected.
    for (final rejection in _rejected) {
      _ledger.record(rejection.text, rejection: rejection.output);
    }
  }
}

/// Makes the checks in [body] against [model]; see [LeanChecks].
Future<void> expectLeanProofs(LeanModel model, String body,
        {String suffix = 'Proofs',
        List<String> imports = const [],
        List<String> opens = const []}) =>
    (LeanChecks()
          ..add(model, body, suffix: suffix, imports: imports, opens: opens))
        .run();

/// Makes [changes] to signals inside a simulator tick and completes once the
/// simulator has processed everything that follows from them, before the
/// next clock edge of a [SimpleClockGenerator] with a period of 10.
///
/// A change made between ticks can lose its edge: ROHD then does not act on
/// an asynchronous reset until the next clock edge.
Future<void> _apply(void Function() changes) {
  final settled = Completer<void>();
  Simulator.injectAction(changes);
  Simulator.registerAction(Simulator.time + 1, settled.complete);
  return settled.future;
}

/// The names of the inputs of [model]'s top module other than [clk].
List<String> leanStimulusInputs(LeanModel model, Logic clk) => [
      for (final entry in model.top.inputs.entries)
        if (!identical(entry.value.srcConnection, clk)) entry.key
    ];

/// Simulates the sequential top module of [model] for [cycles] clock cycles
/// of [clk], calling [drive] midway between sampling edges to set that
/// cycle's inputs, and returns the Lean `#guard` checks replaying the
/// recorded trace.
///
/// Flops are assumed to sample on the rising edge of [clk], or on the falling
/// edge when [fallingEdge] is set. Every input other than [clk] is first
/// driven to `X`, so that state is unknown (and therefore not compared) until
/// the stimulus defines it; a reset or a full flush in [drive] makes the
/// comparison meaningful. [minimumValidSamples] guards against a vacuous
/// trace.
Future<String> leanCosimTrace(
  LeanModel model,
  Logic clk,
  void Function(int cycle) drive, {
  int cycles = 40,
  int minimumValidSamples = 8,
  bool fallingEdge = false,
  String label = 'trace',
}) async {
  for (final name in leanStimulusInputs(model, clk)) {
    final width = model.top.inputs[name]!.width;
    model.driveInput(name, LogicValue.filled(width, LogicValue.x));
  }
  model.clearVectors();
  Simulator.setMaxSimTime(1000000);
  unawaited(Simulator.run());
  for (var cycle = 0; cycle < cycles; cycle++) {
    await (fallingEdge ? clk.nextPosedge : clk.nextNegedge);
    await _apply(() => drive(cycle));
    model.recordVector();
  }
  await Simulator.endSimulation();
  for (final port in model.top.outputs.keys) {
    expect(model.validOutputSamples(port),
        greaterThanOrEqualTo(minimumValidSamples),
        reason: 'Output $port was known in too few cycles for the '
            'co-simulation to be meaningful.');
  }
  return model.vectorGuards(label: label);
}

/// Testbench vectors replaying [model]'s recorded vectors, checking the
/// outputs for which [include] holds and ROHD reported a known value.
///
/// For a sequential module each recorded cycle becomes two vectors: one
/// with [clk] low that applies the cycle's inputs and checks its outputs,
/// then one that raises [clk] to take the sampling edge. With [fallingEdge]
/// the clock is instead held high and then lowered.
List<Vector> _replayVectors(
    LeanModel model, Logic? clk, bool Function(String output) include,
    {bool fallingEdge = false}) {
  final clockName = clk == null
      ? null
      : model.top.inputs.entries
          .firstWhere((e) => identical(e.value.srcConnection, clk))
          .key;
  return [
    for (final vector in model.vectors) ...[
      Vector({
        for (final entry in vector.inputs.entries)
          if (entry.key != clockName) entry.key: entry.value,
        if (clockName != null) clockName: fallingEdge ? 1 : 0,
      }, {
        for (final entry in vector.outputs.entries)
          if (entry.value.isValid && include(entry.key)) entry.key: entry.value,
      }),
      if (clockName != null) Vector({clockName: fallingEdge ? 0 : 1}, {}),
    ]
  ];
}

/// Replays the vectors recorded in [model] against the SystemVerilog that
/// ROHD generates for its top module, simulated by Icarus Verilog.
///
/// The Lean model, ROHD's simulator, and the generated SystemVerilog are
/// thereby compared on identical stimulus. Outputs ROHD reported as `X`, and
/// those named in [exclude], are not checked. For a sequential module, pass
/// the [clk] it was simulated with, which must come from a
/// [SimpleClockGenerator] with a period of 10, and set [fallingEdge] if its
/// registers sample on the falling edge.
void expectSystemVerilogAgrees(LeanModel model,
    {Logic? clk, Set<String> exclude = const {}, bool fallingEdge = false}) {
  final vectors = _replayVectors(model, clk, (o) => !exclude.contains(o),
      fallingEdge: fallingEdge);
  expect(vectors, isNotEmpty);
  SimCompare.checkIverilogVector(model.top, vectors);
}

/// Replays the recorded vectors of the combinational [model], checking only
/// the outputs named in [only], against ROHD's generated SystemVerilog
/// simulated by Verilator. Does nothing when Verilator is not installed,
/// unless `ROHD_REQUIRE_VERILATOR=1`.
void expectVerilatorAgrees(LeanModel model, {required Set<String> only}) {
  SimCompare.checkVerilatorVector(
      model.top, _replayVectors(model, null, only.contains),
      // The outputs that are not checked are left unconnected. Compiling
      // the simulation without optimization is several times faster than
      // running the few vectors it is built for.
      verilatorExtraArgs: const ['-Wno-PINMISSING', '-CFLAGS', '-O0'],
      onSkip: (_) {});
}

/// Simulates every transition of the sequential top module of [model]: for
/// each combination of state and input values, the registers are forced to
/// that state, the inputs applied, and one edge of [clk] simulated. Returns
/// the Lean `#guard` checks that the model makes the same transition, with
/// the same outputs, in every case.
///
/// The state and the inputs other than [clk] must total at most [maxBits]
/// bits. Flops sample on the rising edge of [clk], or the falling edge when
/// [fallingEdge] is set.
Future<String> leanExhaustiveTransitions(LeanModel model, Logic clk,
    {int maxBits = 12, bool fallingEdge = false}) async {
  final names = leanStimulusInputs(model, clk);
  final widths = [for (final name in names) model.top.inputs[name]!.width];
  final inputBits = widths.fold(0, (sum, width) => sum + width);
  final stateBits = model.stateBits;
  expect(stateBits + inputBits, lessThanOrEqualTo(maxBits),
      reason: '${model.topName} has $stateBits state bits and $inputBits '
          'input bits, too many to enumerate.');
  final transitions = 1 << (stateBits + inputBits);
  void driveAll(int value) {
    var remaining = value;
    for (final (index, name) in names.indexed) {
      final width = widths[index];
      model.driveInput(
          name, LogicValue.ofInt(remaining & ((1 << width) - 1), width));
      remaining >>= width;
    }
  }

  model.clearTransitions();
  // No clock edge is simulated with an input unknown.
  driveAll(0);
  Simulator.setMaxSimTime(20 * transitions + 2000);
  unawaited(Simulator.run());
  Future<void> beforeEdge() => fallingEdge ? clk.nextPosedge : clk.nextNegedge;
  // Drive every input high and then low for a cycle each first, so that no
  // transition begins with an edge-sensitive input's previous value still
  // unknown from the start of simulation.
  for (final fill in [(1 << inputBits) - 1, 0]) {
    await beforeEdge();
    await _apply(() => driveAll(fill));
  }
  await beforeEdge();
  for (var state = 0; state < (1 << stateBits); state++) {
    for (var input = 0; input < (1 << inputBits); input++) {
      // Release every input first, so that an asynchronous reset asserted
      // by this transition's inputs is a fresh edge acting on the deposited
      // state.
      await _apply(() => driveAll(0));
      await _apply(() {
        model.depositState(BigInt.from(state));
        driveAll(input);
      });
      model.beginTransition();
      // The edge updates the registers; by the next half cycle they hold
      // the resulting state.
      await beforeEdge();
      model.endTransition();
    }
  }
  await Simulator.endSimulation();
  expect(model.recordedTransitions + model.skippedTransitions, transitions);
  return model.transitionGuards();
}

/// Simulates the sequential top module of [model] along a path that takes
/// every transition in [table] reachable from the state it resets to,
/// recording each cycle as a vector, and returns the number of transitions
/// taken.
///
/// [table] is the [LeanModel.transitionTable] of an exhaustively simulated
/// instance of the same design. Replaying the recorded vectors (with
/// [expectSystemVerilogAgrees]) then compares another simulator with ROHD
/// on every transition the design can make after reset, without access to
/// that simulator's registers. Driving every input high must bring the
/// registers to a known state.
Future<int> leanTransitionTour(LeanModel model, Logic clk,
    List<({String state, Map<String, LogicValue> inputs, String next})> table,
    {bool fallingEdge = false}) async {
  final names = leanStimulusInputs(model, clk);
  final edges = <String, List<int>>{};
  for (final (index, edge) in table.indexed) {
    edges.putIfAbsent(edge.state, () => []).add(index);
  }
  final taken = List.filled(table.length, false);

  /// The first transition of a shortest path from [state] to one not yet
  /// taken, or `null` if none can be reached.
  int? next(String state) {
    final first = <String, int>{};
    final queue = [state];
    final visited = {state};
    for (var head = 0; head < queue.length; head++) {
      final at = queue[head];
      for (final index in edges[at] ?? const <int>[]) {
        final start = first[at] ?? index;
        if (!taken[index]) {
          return start;
        }
        final reached = table[index].next;
        if (visited.add(reached)) {
          first[reached] = start;
          queue.add(reached);
        }
      }
    }
    return null;
  }

  Future<void> beforeEdge() => fallingEdge ? clk.nextPosedge : clk.nextNegedge;
  void drive(LogicValue Function(String name, int width) value) {
    for (final name in names) {
      model.driveInput(name, value(name, model.top.inputs[name]!.width));
    }
  }

  model.clearVectors();
  // No clock edge is simulated with an input unknown. A rising-edge design
  // samples once before the first half cycle ends, which is a cycle of the
  // replay too.
  drive((_, width) => LogicValue.filled(width, LogicValue.one));
  if (!fallingEdge) {
    model.recordVector();
  }
  Simulator.setMaxSimTime(40 * table.length + 2000);
  unawaited(Simulator.run());
  // Too little is known before the first edges for those cycles to compare.
  for (var cycle = 0; cycle < 8 && model.stateKey == null; cycle++) {
    await beforeEdge();
    await _apply(
        () => drive((_, width) => LogicValue.filled(width, LogicValue.one)));
    model.recordVector();
  }
  await beforeEdge();
  final start = model.stateKey;
  expect(start, isNotNull,
      reason: '${model.topName} did not reach a known state.');
  var reachable = 0;
  final states = [start!];
  final seen = {start};
  for (var head = 0; head < states.length; head++) {
    for (final index in edges[states[head]] ?? const <int>[]) {
      reachable++;
      if (seen.add(table[index].next)) {
        states.add(table[index].next);
      }
    }
  }
  var count = 0;
  for (var index = next(start); index != null; count++) {
    final edge = table[index];
    taken[index] = true;
    await _apply(() => drive((name, _) => edge.inputs[name]!));
    model.recordVector();
    await beforeEdge();
    expect(model.stateKey, edge.next,
        reason: '${model.topName} did not repeat a recorded transition.');
    index = next(edge.next);
  }
  await Simulator.endSimulation();
  expect(taken.where((t) => t).length, reachable,
      reason: 'The path through ${model.topName} missed transitions.');
  return count;
}

/// The bits of [value], most significant first, as `0`, `1`, `x`, and `z`.
String _bits(LogicValue value) => [
      for (var i = value.width - 1; i >= 0; i--)
        value[i].toString(includeWidth: false)
    ].join();

/// Simulates the SystemVerilog that ROHD generates for [top] with Icarus
/// Verilog and returns the value of every output for each entry of
/// [stimulus], which gives every input, by name, any four-state value.
///
/// For a sequential [top] name its [clock] input, which the stimulus then
/// omits: each entry is one cycle, applied with the clock low (high when
/// [fallingEdge] is set) and observed before the sampling edge, and the
/// registers start as `X`.
///
/// Without [clock], a sequential [top] is observed after each settled input
/// event, including any clock values explicitly supplied in the stimulus.
///
/// Returns `null` when Icarus Verilog is not installed.
List<Map<String, LogicValue>>? systemVerilogFourState(
    Module top, List<Map<String, LogicValue>> stimulus,
    {String? clock, bool fallingEdge = false}) {
  final ports = {...top.inputs, ...top.outputs};
  for (final port in ports.values) {
    if (port is LogicArray && port.numUnpackedDimensions > 0) {
      throw UnsupportedError('Unpacked array port ${port.name}.');
    }
  }
  final outputs = top.outputs.keys.toList();
  final low = fallingEdge ? 1 : 0;
  final buf = StringBuffer()
    ..writeln(top.dumpSystemVerilog())
    ..writeln('module tb;');
  ports.forEach((name, port) {
    buf.writeln('  logic [${port.width - 1}:0] $name;');
  });
  buf
    ..writeln('  ${top.definitionName} dut('
        '${ports.keys.map((name) => '.$name($name)').join(', ')});')
    ..writeln('  initial begin');
  for (final vector in stimulus) {
    if (clock != null) {
      buf.writeln('    $clock = $low;');
    }
    top.inputs.forEach((name, port) {
      if (name != clock) {
        final value = vector[name]!;
        buf.writeln("    $name = ${port.width}'b${_bits(value)};");
      }
    });
    buf
      ..writeln('    #1;')
      ..writeln('    \$display("${outputs.map((_) => '%b').join(' ')}", '
          '${outputs.join(', ')});');
    if (clock != null) {
      buf
        ..writeln('    $clock = ${1 - low};')
        ..writeln('    #1;');
    }
  }
  buf
    ..writeln(r'    $finish;')
    ..writeln('  end')
    ..writeln('endmodule');
  final directory = Directory.systemTemp.createTempSync('rohd_four_state');
  try {
    final source = File('${directory.path}/tb.sv')
      ..writeAsStringSync(buf.toString());
    final binary = '${directory.path}/tb';
    final ProcessResult compiled;
    try {
      compiled =
          Process.runSync('iverilog', ['-g2012', '-o', binary, source.path]);
    } on ProcessException {
      return null;
    }
    if (compiled.exitCode != 0) {
      fail('Icarus Verilog rejected the SystemVerilog generated for '
          '${top.definitionName}:\n${compiled.stdout}${compiled.stderr}');
    }
    final simulated = Process.runSync('vvp', ['-n', binary]);
    final lines = simulated.stdout
        .toString()
        .split('\n')
        .where((line) => RegExp(r'^[01xz ]+$').hasMatch(line))
        .toList();
    if (simulated.exitCode != 0 || lines.length != stimulus.length) {
      fail('Simulating ${top.definitionName} with Icarus Verilog failed:\n'
          '${simulated.stdout}${simulated.stderr}');
    }
    return [
      for (final line in lines)
        Map.fromIterables(
            outputs, line.trim().split(' ').map(LogicValue.ofString))
    ];
  } finally {
    directory.deleteSync(recursive: true);
  }
}

/// Every four-state value of [width] bits.
Iterable<LogicValue> fourStateValues(int width) sync* {
  const states = [LogicValue.zero, LogicValue.one, LogicValue.x, LogicValue.z];
  for (var code = 0; code < (1 << (2 * width)); code++) {
    yield LogicValue.ofIterable([
      for (var bit = 0; bit < width; bit++) states[(code >> (2 * bit)) & 3]
    ]);
  }
}

/// Every assignment of four-state values to inputs of the given [widths].
List<Map<String, LogicValue>> fourStateAssignments(Map<String, int> widths) {
  var assignments = <Map<String, LogicValue>>[{}];
  widths.forEach((name, width) {
    assignments = [
      for (final value in fourStateValues(width))
        for (final assignment in assignments) {...assignment, name: value}
    ];
  });
  return assignments;
}

/// Simulates the SystemVerilog generated for the top module of the
/// four-state [model] on [stimulus] (see [systemVerilogFourState]), records
/// each resulting vector in the model, and returns the Lean `#guard` checks
/// that the model gives exactly the simulated outputs, `X` and `Z` included.
/// For a sequential top module, [clock] names its clock input.
///
/// Where the simulator is known to depart from the SystemVerilog standard,
/// [standard] replaces the outputs it gave for some inputs with the ones
/// the standard specifies.
///
/// Returns `null`, after marking the test skipped, when Icarus Verilog is
/// not installed.
String? leanFourStateGuards(
    LeanModel model, List<Map<String, LogicValue>> stimulus,
    {String? clock,
    bool fallingEdge = false,
    Map<String, LogicValue> Function(
            Map<String, LogicValue> inputs, Map<String, LogicValue> simulated)?
        standard}) {
  final simulated = systemVerilogFourState(model.top, stimulus,
      clock: clock, fallingEdge: fallingEdge);
  if (simulated == null) {
    markTestSkipped('Icarus Verilog (iverilog) not found.');
    return null;
  }
  model.clearVectors();
  for (final (index, inputs) in stimulus.indexed) {
    model.addVector({
      ...inputs,
      if (clock != null) clock: fallingEdge ? LogicValue.one : LogicValue.zero,
    }, standard?.call(inputs, simulated[index]) ?? simulated[index]);
  }
  return model.vectorGuards();
}

/// Replays settled input events and records every raw four-state ROHD output.
///
/// Unlike [rohdFourStateTrace], this does not add clock edges. Clock/reset
/// transitions must be explicit events, separated from data changes.
/// Call after [Simulator.reset] and before running the simulator.
Future<List<Map<String, LogicValue>>> rohdEventTrace(
    Module dut, List<Map<String, LogicValue>> events) async {
  void drive(Logic port, LogicValue value) {
    if (port is LogicStructure) {
      var offset = 0;
      for (final leaf in port.leafElements) {
        drive(leaf, value.getRange(offset, offset + leaf.width));
        offset += leaf.width;
      }
    } else {
      final source = port.srcConnection;
      if (source == null) {
        throw StateError('Event input ${port.name} has no external driver.');
      }
      source.put(value);
    }
  }

  final observed = <Map<String, LogicValue>>[];
  for (final (j, input) in events.indexed) {
    Simulator.registerAction(10 * j + 1, () {
      input.forEach((name, value) => drive(dut.input(name), value));
      unawaited(Simulator.postTick.first.then((_) {
        observed.add({
          for (final entry in dut.outputs.entries) entry.key: entry.value.value
        });
      }));
    });
  }
  Simulator.setMaxSimTime(10 * events.length + 20);
  await Simulator.run();
  expect(observed, hasLength(events.length));
  return observed;
}

/// Simulates [top] in ROHD's own simulator for one cycle of [clk] per entry
/// of [stimulus], applying that entry's four-state input values (by name)
/// with the clock low (high when [fallingEdge] is set), and returns the
/// value of every output in each cycle before its sampling edge.
Future<List<Map<String, LogicValue>>> rohdFourStateTrace(
    Module top, Logic clk, List<Map<String, LogicValue>> stimulus,
    {bool fallingEdge = false}) async {
  Simulator.setMaxSimTime(20 * stimulus.length + 200);
  unawaited(Simulator.run());
  final observed = <Map<String, LogicValue>>[];
  for (final inputs in stimulus) {
    await (fallingEdge ? clk.nextPosedge : clk.nextNegedge);
    await _apply(() {
      inputs.forEach((name, value) {
        top.input(name).srcConnection!.put(value);
      });
    });
    observed.add({for (final o in top.outputs.entries) o.key: o.value.value});
  }
  await Simulator.endSimulation();
  return observed;
}
