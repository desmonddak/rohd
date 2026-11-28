// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// stimulus.dart
// Inputs made up for a module of which nothing is known but its ports, and
// what ROHD's simulation of it gave for them.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';
import 'dart:convert';
import 'dart:io';
import 'dart:math';

import 'package:crypto/crypto.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/result_store.dart';
import 'package:rohd/src/utilities/simcompare.dart';

/// Inputs applied to a module in ROHD's simulation, and the outputs it
/// gave: something to compare another simulation or a model with, for a
/// module of which nothing is known but its ports.
///
/// - A module with no clock and few enough input bits is given every
///   input.
/// - One with no clock and more is given the values at the limits of each
///   input, in combination, and random values.
/// - One with a clock is run for some cycles from a reset, with every other
///   input random in each.
///
/// Which inputs are clocks and resets is told from their names and their
/// width of one bit, as nothing else says.
class Stimulus {
  /// The module the inputs were applied to.
  final Module module;

  /// What was applied, for a reader: `every input`, `sampled inputs` or
  /// `a trace from reset`.
  final String kind;

  /// The value of every input and then every output, each time they were
  /// observed. For a module with a clock these are successive cycles, each
  /// observed before the clock rises.
  final List<
          ({Map<String, LogicValue> inputs, Map<String, LogicValue> outputs})>
      records = [];

  /// The inputs taken to be clocks.
  final Set<String> clocks;

  /// Whether the reference simulation was replayed from the result store.
  final bool reused;

  /// Identity of a cacheable stimulus's key and exact recorded observations.
  /// Unkeyed simulations have no recorded identity.
  String? get recordFingerprint => _recordFingerprint;
  String? _recordFingerprint;

  Stimulus._(this.module, this.kind, this.clocks, {this.reused = false});

  static String _fingerprint(String key, String observations) =>
      sha256.convert(utf8.encode('$key\x00$observations')).toString();

  String _encode() => jsonEncode({
        'kind': kind,
        'clocks': clocks.toList(),
        'records': [
          for (final record in records)
            [
              for (final ports in [record.inputs, record.outputs])
                {
                  for (final port in ports.entries)
                    port.key: port.value.toString(includeWidth: false)
                }
            ]
        ]
      });

  static Stimulus _decode(Module module, String text) {
    final json = jsonDecode(text) as Map<String, dynamic>;
    final result = Stimulus._(module, json['kind'] as String,
        (json['clocks'] as List).cast<String>().toSet(),
        reused: true);
    Map<String, LogicValue> values(Object? raw, Map<String, Logic> ports) {
      final bits = raw! as Map<String, dynamic>;
      return {
        for (final port in ports.entries)
          port.key: switch (bits[port.key]) {
            final String value when value.length == port.value.width =>
              value.isEmpty ? LogicValue.empty : LogicValue.ofString(value),
            _ => throw FormatException(
                'Cached stimulus has the wrong width for ${port.key}.')
          }
      };
    }

    for (final row in (json['records'] as List).cast<List<dynamic>>()) {
      result.records.add((
        inputs: values(row[0], module.inputs),
        outputs: values(row[1], module.outputs),
      ));
    }
    return result;
  }

  static final _clockName =
      RegExp(r'^(clk|clock)|(clk|clock)$|_(clk|clock)_', caseSensitive: false);
  static final _resetName = RegExp('reset|rst', caseSensitive: false);
  static final _lowName =
      RegExp(r'(reset|rst)_?(n|b|l)$|^n(reset|rst)', caseSensitive: false);

  /// Connects a clock to every input of [module] that is named as one and
  /// is not driven, and returns it, or null if there is none. To be called
  /// before [module] is built, with the [Simulator] newly reset.
  static Logic? attachClock(Module module) {
    final free = [
      for (final entry in module.inputs.entries)
        if (entry.value.width == 1 &&
            _clockName.hasMatch(entry.key) &&
            entry.value.srcConnection != null &&
            entry.value.srcConnection!.srcConnection == null)
          entry.value.srcConnection!
    ];
    if (free.isEmpty) {
      return null;
    }
    final clk = SimpleClockGenerator(10).clk;
    for (final source in free.toSet()) {
      source <= clk;
    }
    return clk;
  }

  /// Whether [module] holds state, as far as ROHD's own storage elements
  /// show.
  static bool holdsState(Module module) =>
      module is Sequential ||
      module is FlipFlop ||
      module.subModules.any(holdsState);

  /// Why running [module] for cycles of [clk] would not model it, or null
  /// if it would: everything in it that is clocked must sample on the
  /// rising edge of a clock that reaches it from the inputs through ports
  /// alone.
  static String? unmodelled(Module module, Logic clk) {
    for (final part in module.subModules) {
      if (part is Sequential) {
        for (final edge in part.triggerEdges) {
          if (!edge.isPosedge) {
            return 'It samples on a falling edge.';
          }
          // Back through the ports to where the trigger comes from.
          Logic? source = part.input(edge.portName);
          while (source != null && !identical(source, clk)) {
            if (source.isOutput) {
              return 'It is clocked by a signal that logic within it makes.';
            }
            source = source.srcConnection;
          }
        }
      }
      final within = unmodelled(part, clk);
      if (within != null) {
        return within;
      }
    }
    return null;
  }

  /// Whether [port] is tied to a constant by whoever built the module, and
  /// so is not an input to vary.
  static bool _fixed(Logic port) => port.srcConnection is Const;

  static void _drive(Logic port, LogicValue value) {
    if (port.width == 0) {
      return;
    }
    final source = port.srcConnection;
    if (source != null) {
      source.put(value);
    } else if (port is LogicStructure) {
      var offset = 0;
      for (final element in port.elements) {
        _drive(element, value.getRange(offset, offset + element.width));
        offset += element.width;
      }
    } else {
      throw StateError('Input ${port.name} has nothing driving it to set.');
    }
  }

  void _record() => records.add((
        inputs: {
          for (final entry in module.inputs.entries)
            entry.key: entry.value.value
        },
        outputs: {
          for (final entry in module.outputs.entries)
            entry.key: entry.value.value
        }
      ));

  static BigInt _random(Random random, int width) {
    var value = BigInt.zero;
    for (var bits = 0; bits < width; bits += 16) {
      value = (value << 16) | BigInt.from(random.nextInt(1 << 16));
    }
    return value & ((BigInt.one << width) - BigInt.one);
  }

  /// The values at the limits of a signal of [width] bits, and at the
  /// 32- and 64-bit limits where simulators change how they hold a value.
  static List<BigInt> _limits(int width) {
    final greatest = (BigInt.one << width) - BigInt.one;
    return {
      BigInt.zero,
      BigInt.one & greatest,
      greatest,
      BigInt.one << (width - 1),
      greatest >> 1,
      for (final edge in const [32, 64])
        if (width > edge) ...[
          (BigInt.one << edge) - BigInt.one,
          BigInt.one << edge
        ],
    }.toList();
  }

  /// Applies inputs to [module], which has been built, and records what it
  /// gives.
  ///
  /// Give as [clk] what [attachClock] returned before it was built. With no
  /// clock, every input is applied if the inputs have at most [everyBits]
  /// bits in all, and otherwise [samples] of them. With one, the module is
  /// run for [cycles] cycles. The same [seed] gives the same inputs.
  ///
  /// With [reuseKey], a hit returns the recorded observations without
  /// driving inputs or advancing the simulator. The caller must supply a
  /// stable identity of the construction, Dart simulation code, and any
  /// external inputs it uses. The closed RTL fingerprint alone does not
  /// identify custom Dart behavior. Omit the key for nondeterministic or
  /// otherwise untracked models.
  ///
  /// Throws [StateError] if the module holds state and has no clock that
  /// could be found, or is clocked in a way that cycles of one clock do not
  /// model ([unmodelled]).
  static Future<Stimulus> apply(Module module,
      {Logic? clk,
      int everyBits = 10,
      int samples = 96,
      int cycles = 48,
      int seed = 1,
      String? reuseKey}) async {
    if (clk != null) {
      final why = unmodelled(module, clk);
      if (why != null) {
        throw StateError('$why A trace of cycles of one clock does not model '
            'that.');
      }
    } else if (holdsState(module)) {
      throw StateError('It holds state and none of its inputs is named as a '
          'clock.');
    }

    final clocks = {
      if (clk != null)
        for (final entry in module.inputs.entries)
          if (entry.value.width == 1 &&
              _clockName.hasMatch(entry.key) &&
              entry.value.srcConnection != null &&
              identical(entry.value.srcConnection!.srcConnection, clk))
            entry.key
    };
    final fingerprint =
        reuseKey == null ? null : ModuleFingerprints(module).closed(module);
    final key = fingerprint == null
        ? null
        : jsonEncode([
            'ROHD stimulus 1',
            reuseKey,
            Platform.version,
            Platform.operatingSystem,
            fingerprint,
            clk != null,
            clocks.toList(),
            everyBits,
            samples,
            cycles,
            seed,
            for (final ports in [module.inputs, module.outputs])
              [
                for (final port in ports.entries)
                  [
                    port.key,
                    port.value.width,
                    if (_fixed(port.value)) '${port.value.srcConnection!.value}'
                  ]
              ]
          ]);
    final store = key == null ? null : ResultStore('exploration-stimulus');
    final known = key == null ? null : store!.lookup(key);
    if (known != null && known.passed) {
      return _decode(module, known.output)
        .._recordFingerprint = _fingerprint(key!, known.output);
    }
    final result =
        await _apply(module, clk, clocks, everyBits, samples, cycles, seed);
    if (key != null && result.records.isNotEmpty) {
      final observations = result._encode();
      store!.record(key, output: observations);
      result._recordFingerprint = _fingerprint(key, observations);
    }
    return result;
  }

  static Future<Stimulus> _apply(Module module, Logic? clk, Set<String> clocks,
      int everyBits, int samples, int cycles, int seed) async {
    final random = Random(seed);
    final inputs = module.inputs;
    if (clk != null) {
      final stimulus = Stimulus._(module, 'a trace from reset', clocks);
      await stimulus._run(clk, cycles, random);
      return stimulus;
    }

    final ports = [
      for (final port in inputs.values)
        if (port.width > 0 && !_fixed(port)) port
    ];
    final bits = ports.fold(0, (sum, port) => sum + port.width);
    if (bits <= everyBits) {
      final stimulus = Stimulus._(module, 'every input', const {});
      for (var assignment = 0; assignment < (1 << bits); assignment++) {
        var shift = 0;
        for (final port in ports) {
          _drive(
              port,
              LogicValue.ofInt(
                  (assignment >> shift) & ((1 << port.width) - 1), port.width));
          shift += port.width;
        }
        stimulus._record();
      }
      return stimulus;
    }

    final stimulus = Stimulus._(module, 'sampled inputs', const {});
    final limits = [for (final port in ports) _limits(port.width)];
    final combinations = limits.fold(
        BigInt.one, (count, pool) => count * BigInt.from(pool.length));
    final all = combinations <= BigInt.from(samples ~/ 2);
    for (var sample = 0; sample < samples; sample++) {
      var remaining = sample;
      for (final (index, port) in ports.indexed) {
        final pool = limits[index];
        final BigInt value;
        if (all && sample < combinations.toInt()) {
          value = pool[remaining % pool.length];
          remaining ~/= pool.length;
        } else if (sample < samples ~/ 2) {
          value = pool[random.nextInt(pool.length)];
        } else {
          value = _random(random, port.width);
        }
        _drive(port, LogicValue.ofBigInt(value, port.width));
      }
      stimulus._record();
    }
    return stimulus;
  }

  /// Runs the module for [cycles] cycles of [clk]: in reset for the first
  /// three, and then with every other input random.
  Future<void> _run(Logic clk, int cycles, Random random) async {
    void drive(int cycle) {
      for (final entry in module.inputs.entries) {
        final port = entry.value;
        if (clocks.contains(entry.key) || port.width == 0 || _fixed(port)) {
          continue;
        }
        if (port.width == 1 && _resetName.hasMatch(entry.key)) {
          final asserted = cycle < 3;
          _drive(
              port,
              LogicValue.ofBool(
                  _lowName.hasMatch(entry.key) ? !asserted : asserted));
        } else {
          _drive(port,
              LogicValue.ofBigInt(_random(random, port.width), port.width));
        }
      }
    }

    // A fault in the simulation is raised wherever the simulator is, and
    // would otherwise leave this waiting for a clock edge.
    final finished = Completer<void>();
    unawaited(runZonedGuarded(() async {
      drive(0);
      Simulator.setMaxSimTime(20 * (cycles + 4));
      unawaited(Simulator.run());
      for (var cycle = 0; cycle < cycles; cycle++) {
        await clk.nextNegedge;
        final settled = Completer<void>();
        Simulator.injectAction(() => drive(cycle));
        Simulator.registerAction(Simulator.time + 1, settled.complete);
        await settled.future;
        _record();
      }
      await Simulator.endSimulation();
      if (!finished.isCompleted) {
        finished.complete();
      }
    }, (error, stack) {
      if (!finished.isCompleted) {
        finished.completeError(error, stack);
      }
    }));
    await finished.future.timeout(const Duration(seconds: 30));
  }

  /// The outputs that were not fully known at some observation although
  /// every input was. For a module with a clock, the cycles of reset and
  /// the two after are left out.
  List<String> get unknownOutputs => [
        for (final name in module.outputs.keys)
          if (records
              .skip(clocks.isEmpty ? 0 : 5)
              .any((record) => !record.outputs[name]!.isValid))
            name
      ];

  /// The records as vectors for [SimCompare], which checks each output
  /// where ROHD gave a known value. For a module with a clock, each cycle
  /// is one vector with the clock low and one that raises it.
  List<Vector> get vectors => [
        for (final record in records) ...[
          Vector({
            for (final entry in record.inputs.entries)
              if (!clocks.contains(entry.key) && entry.value.width > 0)
                entry.key: entry.value,
            for (final clock in clocks) clock: 0,
          }, {
            for (final entry in record.outputs.entries)
              if (entry.value.isValid && entry.value.width > 0)
                entry.key: entry.value,
          }),
          if (clocks.isNotEmpty)
            Vector({for (final clock in clocks) clock: 1}, {}),
        ]
      ];
}
