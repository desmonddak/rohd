// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// explorer.dart
// Exploring classes of module of which nothing is given but the classes:
// building them, dividing their configurations into regions, and checking
// one of each region within an allowance of time.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';
import 'dart:convert';
import 'dart:io';
import 'dart:math';

import 'package:crypto/crypto.dart';
import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/exploration/component_report.dart';
import 'package:rohd/src/exploration/module_shape.dart';
import 'package:rohd/src/exploration/module_signature.dart';
import 'package:rohd/src/exploration/regions.dart';
import 'package:rohd/src/exploration/stimulus.dart';
import 'package:rohd/src/utilities/result_store.dart';
import 'package:rohd/src/utilities/simcompare.dart';

typedef _Sizes = (int, int, int);
typedef _Representative = ({
  String at,
  String role,
  Map<String, Object> point,
});
typedef _Discovery = ({_Sizes sizes, List<_Representative> points});

/// Explores classes of [Module] with nothing from their authors but the
/// classes, and reports what it finds of each.
///
/// For each class:
///
/// 1. An instance is built with arguments made up from the signature of its
///    constructor ([ModuleSignature], which `tool/exploration/
///    generate_builders.dart` writes). The sizes tried first are small; a
///    complaint about the width of a named port is taken as said, and if
///    nothing else is accepted, values are tried at random.
/// 2. Each knob of the signature is varied by itself from that
///    configuration, then several together, building each. What the
///    constructor rejects is its own account of what it supports.
/// 3. The configurations built are divided into regions ([Region]) by the
///    shape of what was generated.
/// 4. The smallest configuration of each region, and then those at its
///    edges, are simulated on made-up inputs ([Stimulus]). The generated
///    SystemVerilog is run in Icarus Verilog and a Lean model is evaluated
///    on the same inputs, and each must agree with the simulation.
///
/// Steps 1 to 3 take at most [elaboration] for a class, and step 4 at most
/// [budget] of work not already known from an earlier run: a check that
/// passed before is not made again (`ResultStore`, `LeanLedger`). What
/// there was no time for is reported as pending.
///
/// The classes are explored one after another. To use more processors,
/// give each of several processes a share of the classes, and put their
/// reports together with [ComponentReport.relate].
///
/// A class that cannot be built from its signature is examined through an
/// example of it, if one is given.
class Explorer {
  /// The time allowed for building configurations of one class. The
  /// configurations are tried in the same order every time, so a class
  /// that reaches [maxPoints] first is explored alike in every run, and
  /// one stopped by the time is explored as far as there was time for.
  final Duration elaboration;

  /// The time allowed for the checks of one class that are not known from
  /// an earlier run.
  final Duration budget;

  /// The most configurations to build of one class.
  final int maxPoints;

  /// Whether an error thrown by a constructor is its way of rejecting
  /// arguments it does not support, and not a fault. By default,
  /// [rejects].
  final bool Function(Object error) isRejection;

  /// Whether [error] says that an argument is not supported: an
  /// [ArgumentError], which names the fault as the argument's, or a
  /// [RohdException]. A [RangeError] is not counted, although it is a kind
  /// of [ArgumentError], because it is also what an index out of range
  /// throws where no one meant to reject anything.
  static bool rejects(Object error) =>
      (error is ArgumentError && error is! RangeError) ||
      error is RohdException;

  /// Whether to compare the generated SystemVerilog, in Icarus Verilog.
  final bool systemVerilog;

  /// Whether to compare a Lean model.
  final bool lean;

  /// The Lean library in whose namespace models are placed.
  final String leanLibrary;

  /// Told the name of each class as its exploration begins.
  final void Function(String name)? progress;

  /// An explorer with these allowances.
  Explorer(
      {this.elaboration = const Duration(seconds: 10),
      this.budget = const Duration(seconds: 10),
      this.maxPoints = 40,
      bool Function(Object error)? isRejection,
      this.systemVerilog = true,
      this.lean = true,
      this.leanLibrary = 'Rohd',
      this.progress})
      : isRejection = isRejection ?? rejects;

  /// The sizes tried first: a number, a width and a length for every knob
  /// that the signature gives no default.
  static const _sizes = [
    (4, 8, 2), (2, 8, 2), (8, 8, 2), (1, 8, 1), (3, 4, 2), //
    (4, 4, 4), (2, 2, 2), (1, 1, 1), (16, 16, 2), (8, 8, 4),
  ];

  /// The values a number or width is given when varied, nearest first.
  static const _numbers = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 24, 31, 32, 33, 64, 65, //
  ];
  static const _lengths = [1, 2, 3, 4, 5, 8];

  /// The most bits of port, in all, of a module whose simulation is
  /// compared with others: tables of wider values take the tools long.
  static const _widestCompared = 4096;

  /// Explores the classes with [signatures], and reports on each in the
  /// same order.
  ///
  /// Each of [examples] builds an instance of some class, and is named for
  /// the report. A class that could not be built from its signature is
  /// examined through the first example that is an instance of it.
  ///
  /// Set [simulationSources] only for deterministic signatures whose
  /// builder, simulator code and external inputs are identified by that
  /// key. Only the ROHD observations at the exact configuration are
  /// reused; each backend still checks its own evidence. Examples are not
  /// eligible for this lookup.
  ///
  /// With [discoverySources], completed signature sweeps can also reuse
  /// their report and representative recipes. This identity must cover
  /// the builders and rejection classification. The representatives are
  /// still constructed and checked under this run's backend settings.
  Future<List<ComponentReport>> explore(List<ModuleSignature> signatures,
      {Map<String, Module Function()> examples = const {},
      String? simulationSources,
      String? discoverySources}) async {
    final lake = lean ? findLake() : null;
    final components = [
      for (final signature in signatures) _Component(signature)
    ];
    for (final component in components) {
      progress?.call(component.report.name);
      await _fromSignature(
          component, lake, simulationSources, discoverySources);
    }

    final byName = {
      for (final component in components) component.report.name: component
    };
    // An example is built to find what it is an example of, so none is
    // unless some class is without an instance.
    final wanting = components.any((component) => !component.report.examined);
    for (final example in wanting
        ? examples.entries
        : const <MapEntry<String, Module Function()>>[]) {
      final _Component? component;
      try {
        component = byName[_className(example.value())];
        // An example that does not build shows nothing.
        // ignore: avoid_catches_without_on_clauses
      } catch (_) {
        continue;
      }
      if (component == null || component.report.examined) {
        continue;
      }
      progress?.call('${component.report.name}, from ${example.key}');
      component.report.how = 'from the example ${example.key}';
      await _examine(component, example.value, lake,
          at: 'the example', role: 'example');
      if (component.report.checks.isNotEmpty) {
        component.report.built = 1;
      } else {
        component.report.how = 'not built';
      }
    }

    if (lake != null) {
      await closeLeanSession();
    }

    for (final component in components) {
      final report = component.report..work = component.spent;
      for (final check in report.checks) {
        if (check.outcome == CheckOutcome.disagrees ||
            check.outcome == CheckOutcome.notAccepted) {
          report.findings.add('${check.what} ${check.outcome.text} at '
              '${check.at}: ${check.detail}');
        }
      }
    }
    return ComponentReport.relate(
        [for (final component in components) component.report]);
  }

  static String _className(Object instance) =>
      '${instance.runtimeType}'.split('<').first;

  /// A configuration for a reader.
  static String _describe(Map<String, Object> point) {
    final paths = point.keys.toList()..sort();
    return paths.isEmpty
        ? 'no parameters'
        : paths
            .map((path) => '`$path` ${'${point[path]}'.split('.').last}')
            .join(', ');
  }

  static String _brief(Object error, [int length = 200]) {
    final text = '$error'.split('\n').first.trim();
    return text.length > length ? '${text.substring(0, length)}…' : text;
  }

  static final _wrongWidth =
      RegExp(r'(\w+) has the wrong width\. Expected (\d+) but found (\d+)');

  Future<void> _fromSignature(_Component component, String? lake,
      String? simulationSources, String? discoverySources) async {
    final signature = component.signature;
    final key = discoverySources == null
        ? null
        : jsonEncode([
            'ROHD discovery 1',
            discoverySources,
            Platform.version,
            Platform.operatingSystem,
            signature.library,
            signature.name,
            elaboration.inMicroseconds,
            maxPoints,
          ]);
    final store = key == null ? null : ResultStore('exploration-discovery');
    final known = key == null ? null : store!.lookup(key);
    final recorded = known?.passed ?? false;
    final _Discovery discovery;
    if (recorded) {
      final saved = jsonDecode(known!.output) as Map<String, dynamic>;
      final sizes = (saved['sizes'] as List).cast<int>();
      discovery = (
        sizes: (sizes[0], sizes[1], sizes[2]),
        points: [
          for (final recipe in (saved['points'] as List).cast<List<dynamic>>())
            (
              at: recipe[0] as String,
              role: recipe[1] as String,
              point: (recipe[2] as Map<String, dynamic>).cast<String, Object>(),
            )
        ],
      );
      component.report =
          ComponentReport.fromJson(saved['report'] as Map<String, dynamic>)
            ..elaboration = Duration.zero
            ..reusedDiscovery = true;
    } else {
      final found = await _discover(component);
      if (found == null) {
        return;
      }
      discovery = found;
      final report = component.report;
      if (key != null &&
          report.failed == 0 &&
          report.elaboration < elaboration) {
        final points = [
          for (final p in discovery.points) _recordPoint(signature, p.point)
        ];
        if (points.every((p) => p != null)) {
          final sizes = discovery.sizes;
          store!.record(key,
              output: jsonEncode({
                'sizes': [sizes.$1, sizes.$2, sizes.$3],
                'report': report.toJson(),
                'points': [
                  for (final (index, p) in discovery.points.indexed)
                    [p.at, p.role, points[index]!]
                ],
              }));
        }
      }
    }

    final (number, width, length) = discovery.sizes;
    for (final p in discovery.points) {
      final settings = simulationSources == null
          ? null
          : recorded
              ? p.point
              : _recordPoint(signature, p.point);
      await _examine(
          component,
          () => recorded
              ? signature.reconstruct(p.point,
                  number: number, width: width, length: length)
              : signature
                  .construct(p.point,
                      number: number, width: width, length: length)
                  .module,
          lake,
          at: p.at,
          role: p.role,
          stimulusKey: settings == null
              ? null
              : jsonEncode([
                  simulationSources,
                  signature.library,
                  signature.name,
                  [number, width, length],
                  settings
                ]));
    }
  }

  /// Sweeps a signature and selects the smallest and edge points of each
  /// observed region. Backend outcomes are not part of this discovery.
  Future<_Discovery?> _discover(_Component component) async {
    final signature = component.signature;
    final report = component.report;
    final watch = Stopwatch()..start();
    final random = Random(1);
    bool inTime() =>
        watch.elapsed < elaboration &&
        report.built + report.rejected + report.failed < maxPoints;

    // The outcome of building at a point, with what each knob was.
    Future<
        ({
          Map<String, Object>? built,
          ModuleShape? shape,
          Object? error,
          bool rejected,
          NotSynthesizedException? obstacle
        })> attempt(Map<String, Object> point, _Sizes sizes) async {
      try {
        final made = signature.construct(point,
            number: sizes.$1, width: sizes.$2, length: sizes.$3);
        await made.module.build();
        final shape = ModuleShape(made.module);
        report.built++;
        return (
          built: made.point,
          shape: shape,
          error: null,
          rejected: false,
          obstacle: null
        );
      } on NotSynthesizedException catch (obstacle) {
        return (
          built: null,
          shape: null,
          error: obstacle,
          rejected: false,
          obstacle: obstacle
        );
        // Whatever a constructor throws is what is being found out.
        // ignore: avoid_catches_without_on_clauses
      } catch (error) {
        final rejected = isRejection(error);
        if (rejected) {
          report.rejected++;
        } else {
          report.failed++;
          final kind = '${error.runtimeType}';
          final known = report.failures[kind];
          report.failures[kind] = (
            count: (known?.count ?? 0) + 1,
            message: known?.message ?? _brief(error),
            at: known?.at ?? _describe(point)
          );
        }
        return (
          built: null,
          shape: null,
          error: error,
          rejected: rejected,
          obstacle: null
        );
      }
    }

    // The first configuration accepted.
    Map<String, Object>? start;
    ModuleShape? startShape;
    var sizes = _sizes.first;
    Object? complaint;
    search:
    for (final trial in _sizes) {
      var point = <String, Object>{};
      for (var repairs = 0; repairs < 8; repairs++) {
        final result = await attempt(point, trial);
        if (result.built != null) {
          start = result.built;
          startShape = result.shape;
          sizes = trial;
          break search;
        }
        if (result.obstacle != null) {
          report.obstacle = '${result.obstacle}';
          break search;
        }
        complaint ??= result.error;
        // A port said to have the wrong width is given the width wanted.
        final wanted = _wrongWidth.firstMatch('${result.error}');
        final knob = wanted == null
            ? null
            : signature.knobs.values
                .where((knob) =>
                    knob.kind == KnobKind.width &&
                    RegExp('(^|[.\\[\\]])${wanted.group(1)}\\.width\$',
                            caseSensitive: false)
                        .hasMatch(knob.path) &&
                    point[knob.path] != int.parse(wanted.group(2)!))
                .firstOrNull;
        if (knob == null) {
          break;
        }
        point = {...point, knob.path: int.parse(wanted!.group(2)!)};
      }
    }
    if (start == null && report.obstacle == null) {
      // Uniform seeds miss boundaries such as a zero index into one entry,
      // or a result that must be wider than its operands.
      const small = (1, 1, 1);
      for (final knob in signature.knobs.values.toList()) {
        if (!inTime()) {
          break;
        }
        final value = switch (knob.kind) {
          KnobKind.number => 0,
          KnobKind.width => 2,
          _ => null,
        };
        if (value == null) {
          continue;
        }
        final result = await attempt({knob.path: value}, small);
        if (result.built != null) {
          start = result.built;
          startShape = result.shape;
          sizes = small;
          break;
        }
        if (result.obstacle != null) {
          report.obstacle = '${result.obstacle}';
          break;
        }
      }
    }
    for (var trial = 0;
        start == null && report.obstacle == null && trial < 60 && inTime();
        trial++) {
      final point = {
        for (final knob in signature.knobs.values)
          knob.path: _anyValue(knob, random)
      };
      final result = await attempt(point, _sizes.first);
      start = result.built;
      startShape = result.shape;
      if (result.obstacle != null) {
        report.obstacle = '${result.obstacle}';
      }
    }
    if (start == null) {
      report
        ..obstacle ??= 'no arguments made up for it were accepted'
            '${complaint == null ? '' : ': ${_brief(complaint)}'}'
        ..elaboration = watch.elapsed;
      return null;
    }
    report.how = 'from its signature';

    // Every configuration built, by what each knob was.
    final built = <String, ({Map<String, Object> point, ModuleShape shape})>{
      _describe(start): (point: start, shape: startShape!)
    };
    final tried = {_describe(start)};
    KnobReport knobReport(Knob knob) => report.knobs[knob.path] ??=
        KnobReport(knob.path, knob.kind.name, start![knob.path] ?? knob.base)
          ..accepted.addAll(
              start.containsKey(knob.path) ? [start[knob.path]!] : const []);

    // How long building took at each value of a knob, or of the knobs of a
    // kind together. A generator may grow as fast as two to the power of
    // a parameter, and a build cannot be interrupted, so a value is tried
    // only if the growth seen so far says there is time for it.
    final took = <String, List<({int value, int microseconds})>>{};
    final limit = min(elaboration.inMicroseconds ~/ 4, 500000);
    bool affordable(String axis, int value) {
      final seen = took[axis];
      if (seen == null || seen.isEmpty) {
        return true;
      }
      final last = seen.last;
      if (value <= last.value) {
        return true;
      }
      // How much longer each step took, over all that has been seen and
      // over the last few values, whichever is the more. One slow build is
      // not growth.
      var growth = 1.0;
      for (final before in [
        seen.first,
        if (seen.length > 3) seen[seen.length - 4]
      ]) {
        if (before.value < last.value) {
          growth = max(
              growth,
              pow(last.microseconds / before.microseconds,
                      1 / (last.value - before.value))
                  .toDouble());
        }
      }
      return last.microseconds * pow(growth, value - last.value) < limit;
    }

    Future<void> visit(Map<String, Object> changes,
        {Knob? knob, Object? value, String? axis}) async {
      final point = {...start!, ...changes};
      if (axis != null && value is int && !affordable(axis, value)) {
        return;
      }
      if (!tried.add(_describe(point))) {
        return;
      }
      final timer = Stopwatch()..start();
      final result = await attempt(point, sizes);
      if (axis != null && value is int && result.built != null) {
        // Small times are mostly noise.
        took.putIfAbsent(axis, () => []).add(
            (value: value, microseconds: max(2000, timer.elapsedMicroseconds)));
      }
      if (result.built != null) {
        built[_describe(result.built!)] =
            (point: result.built!, shape: result.shape!);
      }
      if (knob != null) {
        (result.built != null
                ? knobReport(knob).accepted
                : result.rejected
                    ? knobReport(knob).rejected
                    : knobReport(knob).failed)
            .add(value!);
      }
    }

    // Each knob by itself, and those of a kind together, nearest values
    // first so that every knob has a turn before the time is up.
    for (var rank = 0; rank < _numbers.length + 1 && inTime(); rank++) {
      final knobs = signature.knobs.values.toList();
      for (final knob in knobs) {
        knobReport(knob);
        final candidates = switch (knob.kind) {
          KnobKind.number => [..._numbers, 0],
          KnobKind.width => _numbers,
          KnobKind.length => _lengths,
          KnobKind.toggle => [!(start[knob.path] as bool? ?? false)],
          KnobKind.choice => knob.choices,
        };
        if (rank < candidates.length &&
            candidates[rank] != start[knob.path] &&
            inTime()) {
          await visit({knob.path: candidates[rank]},
              knob: knob, value: candidates[rank], axis: knob.path);
        }
      }
      for (final kind in const [KnobKind.width, KnobKind.number]) {
        final together = knobs.where((knob) => knob.kind == kind).toList();
        if (together.length > 1 && rank < _numbers.length && inTime()) {
          await visit({for (final knob in together) knob.path: _numbers[rank]},
              value: _numbers[rank], axis: 'every ${kind.name}');
        }
      }
    }
    // Several at once, each at a value it was accepted at by itself and
    // that did not take long.
    final quick = {
      for (final knob in report.knobs.values)
        knob.path: [
          for (final value in knob.accepted)
            if (value is! int ||
                (took[knob.path] ?? const []).every((timed) =>
                    timed.value != value || timed.microseconds * 8 < limit))
              value
        ]
    };
    for (var trial = 0; trial < maxPoints && inTime(); trial++) {
      await visit({
        for (final entry in quick.entries)
          if (entry.value.isNotEmpty)
            entry.key: entry.value[random.nextInt(entry.value.length)]
      });
    }
    report.elaboration = watch.elapsed;

    // The knobs that are numbers place a configuration; the rest tell
    // regions apart.
    final knobs = signature.knobs.values.toList()
      ..sort((a, b) => a.path.compareTo(b.path));
    final regions = Region.find([
      for (final configuration in built.values)
        ShapedPoint(
            configuration.point,
            [
              for (final knob in knobs)
                if (knob.kind != KnobKind.choice)
                  switch (configuration.point[knob.path]) {
                    final int number => number,
                    true => 1,
                    _ => 0,
                  }
            ],
            configuration.shape,
            choices: [
              for (final knob in knobs)
                if (knob.kind == KnobKind.choice)
                  '${configuration.point[knob.path]}'
            ].join(' '))
    ]);
    final numeric = [
      for (final knob in knobs)
        if (knob.kind != KnobKind.choice) knob.path
    ];
    for (final region in regions) {
      final extent = region.extent;
      report.regions.add(RegionReport(
          points: region.points.length,
          representative: _describe(region.representative.point),
          extent: {
            for (final (index, path) in numeric.indexed)
              if (extent[index].least != extent[index].greatest)
                path: '${extent[index].least} to ${extent[index].greatest}'
          },
          constant: region.constant,
          linear: region.linear,
          exponential: region.exponential,
          unexplained: region.unexplained.length,
          tested: region.tested));
    }

    // The smallest of every region before the edges of any.
    return (
      sizes: sizes,
      points: [
        for (final (index, region) in regions.indexed)
          (
            at: _describe(region.representative.point),
            role: '${index + 1}, its smallest',
            point: region.representative.point,
          ),
        for (final (index, region) in regions.indexed)
          for (final edge in region.edges)
            (
              at: _describe(edge.point),
              role: '${index + 1}, an edge',
              point: edge.point
            ),
      ],
    );
  }

  static Map<String, Object>? _recordPoint(
      ModuleSignature signature, Map<String, Object> point) {
    final settings = <String, Object>{};
    for (final path in point.keys.toList()..sort()) {
      final value = point[path]!;
      switch (value) {
        case int() || bool() || String():
          settings[path] = value;
        case Enum():
          final index = signature.knobs[path]?.choices.indexOf(value) ?? -1;
          if (index < 0) {
            return null;
          }
          settings[path] = [index];
        default:
          return null; // No stable representation of this argument.
      }
    }
    return settings;
  }

  static Object _anyValue(Knob knob, Random random) => switch (knob.kind) {
        KnobKind.number => const [1, 2, 3, 4, 5, 8, 16][random.nextInt(7)],
        KnobKind.width => const [1, 1, 2, 4, 8][random.nextInt(5)],
        KnobKind.length => const [1, 2, 3, 4][random.nextInt(4)],
        KnobKind.toggle => random.nextBool(),
        KnobKind.choice => knob.choices[random.nextInt(knob.choices.length)],
      };

  /// Simulates the module that [build] constructs on made-up inputs, runs
  /// its SystemVerilog on them, and prepares a Lean model to be evaluated
  /// on them, unless the time for [component] is used up.
  Future<void> _examine(
      _Component component, Module Function() build, String? lake,
      {required String at, required String role, String? stimulusKey}) async {
    final report = component.report;
    CheckReport note(String what, String stimulus, CheckOutcome outcome,
        {String detail = ''}) {
      final check =
          CheckReport(what, at, role, stimulus, outcome, detail: detail);
      report.checks.add(check);
      return check;
    }

    const systemVerilogName = 'SystemVerilog in Icarus Verilog';
    const leanName = 'Lean model';
    if (component.spent >= budget) {
      if (systemVerilog) {
        note(systemVerilogName, '', CheckOutcome.pending);
      }
      if (lean) {
        note(leanName, '', CheckOutcome.pending);
      }
      return;
    }

    final watch = Stopwatch()..start();
    final Module module;
    final Stimulus stimulus;
    await Simulator.reset();
    try {
      module = build();
      final clk = Stimulus.attachClock(module);
      await module.build();
      report.parts.addAll(_classesWithin(module));
      if (module.outputs.isEmpty) {
        note('Simulation', '', CheckOutcome.notApplicable,
            detail: 'It has no outputs.');
        return;
      }
      final bits = [...module.inputs.values, ...module.outputs.values]
          .fold(0, (sum, port) => sum + port.width);
      if (bits > _widestCompared) {
        note('Simulation', '', CheckOutcome.notApplicable,
            detail: 'Its ports have $bits bits in all, more than the '
                '$_widestCompared that are compared here.');
        return;
      }
      stimulus = await Stimulus.apply(module, clk: clk, reuseKey: stimulusKey);
      // Whatever goes wrong in simulating it is reported and not raised.
      // ignore: avoid_catches_without_on_clauses
    } catch (error) {
      note('Simulation', '', CheckOutcome.notApplicable, detail: _brief(error));
      return;
    } finally {
      await Simulator.reset();
      component.spent += watch.elapsed;
    }
    if (stimulus.reused) {
      report.reusedStimuli++;
    }
    final applied = '${stimulus.kind}, ${stimulus.records.length} '
        '${stimulus.clocks.isEmpty ? 'of them' : 'cycles'}';
    final unknown = stimulus.unknownOutputs;
    if (unknown.isNotEmpty && stimulus.clocks.isEmpty) {
      final finding = 'Outputs not fully known although every input was: '
          '${unknown.join(', ')}';
      if (!report.findings.any((known) => known.startsWith(finding))) {
        report.findings.add('$finding (first at $at).');
      }
    }

    if (systemVerilog) {
      final check = note(systemVerilogName, applied, CheckOutcome.agrees);
      final reusedBefore = ResultStore.reused['icarus'] ?? 0;
      final printed = <String>[];
      watch
        ..reset()
        ..start();
      try {
        final agrees = runZoned(
            () => SimCompare.iverilogVector(module, stimulus.vectors),
            zoneSpecification: ZoneSpecification(
                print: (self, parent, zone, line) => printed.add(line)));
        if (agrees == null) {
          check.outcome = CheckOutcome.unavailable;
        } else if (!agrees) {
          // A value that differs is said to be. Anything else is Icarus
          // Verilog refusing what it was given, or warning of it.
          final said = printed.join(' ');
          check
            ..outcome = said.contains('Expected') && said.contains('but found')
                ? CheckOutcome.disagrees
                : CheckOutcome.notAccepted
            ..detail = said.isEmpty
                ? 'Icarus Verilog gave a warning of a kind that is not shown.'
                : _brief(said, 400);
        }
      } on ProcessException {
        check.outcome = CheckOutcome.unavailable;
        // A module that cannot be written or run is reported.
        // ignore: avoid_catches_without_on_clauses
      } catch (error) {
        check
          ..outcome = CheckOutcome.notApplicable
          ..detail = _brief(error);
      }
      check
        ..time = watch.elapsed
        ..reused = (ResultStore.reused['icarus'] ?? 0) > reusedBefore;
      if (!check.reused) {
        component.spent += check.time;
      }
    }

    if (lean && lake == null) {
      note(leanName, applied, CheckOutcome.unavailable);
    } else if (lean) {
      final check = note(leanName, applied, CheckOutcome.pending);
      watch
        ..reset()
        ..start();
      try {
        final name = 'X${report.name}_'
            '${sha256.convert(utf8.encode(at)).toString().substring(0, 8)}';
        final identity = stimulus.recordFingerprint;
        final key = identity == null
            ? null
            : jsonEncode(
                ['ROHD exploration Lean 1', identity, leanLibrary, name]);
        final store = key == null ? null : ResultStore('exploration-lean');
        final prepared =
            key != null && stimulus.reused ? store!.lookup(key) : null;
        if (prepared != null &&
            prepared.passed &&
            LeanChecks.hasCurrentPass(prepared.output)) {
          check
            ..outcome = CheckOutcome.agrees
            ..reused = true
            ..time = watch.elapsed;
          report.reusedLeanTranslations++;
          return;
        }
        LeanModel model;
        try {
          model = LeanModel(module,
              synthesizer: LeanSynthesizer(library: leanLibrary), name: name);
        } on LeanSynthesisException catch (error) {
          if (!'$error'.contains('invalidConstantsAsZero')) {
            rethrow;
          }
          // Where a constant is unknown ROHD's output is too, and is not
          // compared.
          model = LeanModel(module,
              synthesizer: LeanSynthesizer(
                  library: leanLibrary, invalidConstantsAsZero: true),
              name: name);
        }
        for (final record in stimulus.records) {
          model.addVector(record.inputs, record.outputs);
        }
        final checks = LeanChecks()
          ..add(model, model.vectorGuards(), suffix: 'Agrees');
        component.spent += watch.elapsed;
        watch.stop();
        await _decide(component, check, checks);
        if (key != null && check.outcome == CheckOutcome.agrees) {
          store!.record(key, output: checks.standaloneText);
        }
        // A module that cannot be translated is reported.
        // ignore: avoid_catches_without_on_clauses
      } catch (error) {
        check
          ..outcome = CheckOutcome.notApplicable
          ..detail = 'Not translated: ${_brief(error)}';
        if (watch.isRunning) {
          component.spent += watch.elapsed;
        }
      }
    }
  }

  /// Has Lean make [checks], the one check that [check] reports, within
  /// what is left of the time for [component].
  Future<void> _decide(
      _Component component, CheckReport check, LeanChecks checks) async {
    final remaining = budget - component.spent;
    if (remaining <= Duration.zero) {
      return;
    }
    final outcome = (await checks.each(limit: remaining)).single;
    check
      ..reused = outcome.reused
      ..time = outcome.time;
    if (!outcome.reused) {
      component.spent += outcome.time;
    }
    switch (outcome.passed) {
      case true:
        check.outcome = CheckOutcome.agrees;
      case null:
        check.detail = 'Lean had not finished in the time that was left.';
      case false:
        // A comparison that fails says so; anything else is Lean refusing
        // the model itself.
        check
          ..outcome = outcome.output.contains('#guard') ||
                  outcome.output.contains('did not evaluate to')
              ? CheckOutcome.disagrees
              : CheckOutcome.notAccepted
          ..detail = _brief(outcome.output, 400);
    }
  }

  /// The names of the classes of the modules within [module].
  static Set<String> _classesWithin(Module module) => {
        for (final part in module.subModules) ...{
          _className(part),
          ..._classesWithin(part)
        }
      };
}

/// One class being explored.
class _Component {
  final ModuleSignature signature;
  ComponentReport report;

  /// The time spent on work that an earlier run had not done.
  Duration spent = Duration.zero;

  _Component(this.signature)
      : report = ComponentReport(signature.name, signature.library);
}
