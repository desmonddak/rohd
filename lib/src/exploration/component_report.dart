// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// component_report.dart
// What exploring one class of module found, as facts.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:convert';
import 'dart:io';

/// How one knob behaved when it alone was varied from the first
/// configuration that was accepted.
class KnobReport {
  /// The knob's path in the signature.
  final String path;

  /// What it sets: the name of a `KnobKind`.
  final String kind;

  /// Its value in the first configuration that was accepted.
  final Object? start;

  /// The values at which the module was built.
  final List<Object> accepted = [];

  /// The values the constructor rejected, by throwing an error that says
  /// an argument is not supported.
  final List<Object> rejected = [];

  /// The values at which construction ended in any other error.
  final List<Object> failed = [];

  /// A knob at [path] of [kind] that began at [start].
  KnobReport(this.path, this.kind, this.start);

  /// For a document.
  Map<String, Object?> toJson() => {
        'path': path,
        'kind': kind,
        'start': '$start',
        'accepted': accepted.map((value) => '$value').toList(),
        'rejected': rejected.map((value) => '$value').toList(),
        'failed': failed.map((value) => '$value').toList(),
      };
}

/// One region of a component's configurations, in which its generator
/// produced one design up to numbers that follow laws.
class RegionReport {
  /// How many configurations were found in it.
  final int points;

  /// The configuration at which it is examined: the smallest.
  final String representative;

  /// The least and greatest value of each knob among its configurations,
  /// by path.
  final Map<String, String> extent;

  /// How many numbers of the design are the same throughout.
  final int constant;

  /// How many vary as a linear function of the knobs.
  final int linear;

  /// How many vary with two to the power of a knob.
  final int exponential;

  /// How many do neither.
  final int unexplained;

  /// How many configurations the laws were tested on beyond those that
  /// determine them.
  final int tested;

  /// A region as found.
  RegionReport(
      {required this.points,
      required this.representative,
      required this.extent,
      required this.constant,
      required this.linear,
      required this.exponential,
      required this.unexplained,
      required this.tested});

  /// For a document.
  Map<String, Object?> toJson() => {
        'points': points,
        'representative': representative,
        'extent': extent,
        'constant': constant,
        'linear': linear,
        'exponential': exponential,
        'unexplained': unexplained,
        'tested': tested,
      };
}

/// What became of a check.
enum CheckOutcome {
  /// The two things compared agree.
  agrees('agrees'),

  /// They do not.
  disagrees('DISAGREES'),

  /// The tool did not accept what it was given (Lean the model, Icarus
  /// Verilog the generated SystemVerilog), so nothing was compared.
  notAccepted('NOT ACCEPTED BY THE TOOL'),

  /// The check could not be made of this module.
  notApplicable('not applicable'),

  /// The tool that makes it is not installed.
  unavailable('tool not installed'),

  /// The time allowed for the component ran out first.
  pending('pending: out of time');

  /// For a reader.
  final String text;

  const CheckOutcome(this.text);
}

/// One check of one configuration of a component.
class CheckReport {
  /// What is compared with ROHD's simulation: `Lean model` or
  /// `SystemVerilog`.
  final String what;

  /// The configuration.
  final String at;

  /// Which region the configuration stands for, counted from one, and
  /// whether it is the region's representative or one of its edges.
  final String role;

  /// The inputs applied: `every input`, and how many.
  final String stimulus;

  /// What became of it.
  CheckOutcome outcome;

  /// Why, where that needs saying.
  String detail;

  /// How long it took, if it was made in this run.
  Duration time;

  /// Whether the result was known from an earlier run.
  bool reused;

  /// A check of [what] at [at].
  CheckReport(this.what, this.at, this.role, this.stimulus, this.outcome,
      {this.detail = '', this.time = Duration.zero, this.reused = false});

  /// For a document.
  Map<String, Object?> toJson() => {
        'what': what,
        'at': at,
        'role': role,
        'stimulus': stimulus,
        'outcome': outcome.name,
        'detail': detail,
        'milliseconds': time.inMilliseconds,
        'reused': reused,
      };
}

/// What exploring one class of module found.
///
/// These are facts and no score: how it was built, how its configurations
/// divide, what was checked and how, what is left for lack of time, and
/// what its author could add that would show most.
class ComponentReport {
  /// The name of the class.
  final String name;

  /// The library that declares it.
  final String library;

  /// How an instance was come by: `from its signature`, `from the example
  /// X`, or `not built`.
  String how = 'not built';

  /// What stood in the way of building it from its signature, if anything
  /// did.
  String? obstacle;

  /// The other classes within whose instances one of this class was seen.
  final Set<String> partOf = {};

  /// The classes of the modules within the instances of this class that
  /// were examined.
  final Set<String> parts = {};

  /// Its knobs, by path.
  final Map<String, KnobReport> knobs = {};

  /// How many configurations were built.
  int built = 0;

  /// How many the constructor rejected, by throwing an error that says an
  /// argument is not supported.
  int rejected = 0;

  /// How many ended in another error.
  int failed = 0;

  /// The other errors, by kind, each with one message and one configuration
  /// that gave it.
  final Map<String, ({int count, String message, String at})> failures = {};

  /// The regions, smallest first.
  final List<RegionReport> regions = [];

  /// The checks made or left pending.
  final List<CheckReport> checks = [];

  /// What was seen that a reader should know: an output that was unknown
  /// for known inputs, a disagreement.
  final List<String> findings = [];

  /// How long building configurations took.
  Duration elaboration = Duration.zero;

  /// Whether the configuration sweep and regions are from a recorded run.
  bool reusedDiscovery = false;

  /// How long the checks that were not known from an earlier run took.
  Duration work = Duration.zero;

  /// How many configurations reused their ROHD stimulus instead of
  /// running the Dart simulator again.
  int reusedStimuli = 0;

  /// How many Lean checks found their exact passing artifact without
  /// translating the module again.
  int reusedLeanTranslations = 0;

  /// A report on the class [name] of [library].
  ComponentReport(this.name, this.library);

  /// Whether an instance was built from the signature with nothing else.
  bool get fromSignature => how == 'from its signature';

  /// Whether any instance was examined.
  bool get examined => how != 'not built';

  /// How many checks had each outcome.
  Map<CheckOutcome, int> get outcomes => {
        for (final outcome in CheckOutcome.values)
          if (checks.any((check) => check.outcome == outcome))
            outcome: checks.where((check) => check.outcome == outcome).length
      };

  /// The one addition by its author that would show most.
  String get suggestion {
    if (checks.any((check) =>
        check.outcome == CheckOutcome.disagrees ||
        check.outcome == CheckOutcome.notAccepted)) {
      return 'Look at the finding first: the component, ROHD, its '
          'translation to Lean or this exploration is wrong.';
    }
    if (!examined) {
      return partOf.isEmpty
          ? 'An example builder: $obstacle.'
          : 'An example builder: $obstacle. It was seen only as a part of '
              '${partOf.join(', ')}, and checked only as that.';
    }
    if (checks.isEmpty) {
      return 'An example with a clock that can be found, or a test: nothing '
          'could be applied to it.';
    }
    if (failed > 0 && failed >= built) {
      return 'Rejecting the configurations it does not support with an '
          'ArgumentError: $failed ended in another error, so what it '
          'supports cannot be told from what breaks it.';
    }
    final pending = outcomes[CheckOutcome.pending];
    if (pending != null) {
      return 'Ranges for its parameters, or a larger allowance of time: '
          '$pending checks are pending.';
    }
    return 'A reference function or a specification: what was checked is '
        'that the simulation, the generated SystemVerilog and the Lean model '
        'agree, not that they are right.';
  }

  /// For a document.
  Map<String, Object?> toJson() => {
        'name': name,
        'library': library,
        'how': how,
        'obstacle': obstacle,
        'partOf': partOf.toList(),
        'parts': parts.toList(),
        'knobs': [for (final knob in knobs.values) knob.toJson()],
        'built': built,
        'rejected': rejected,
        'failed': failed,
        'failures': {
          for (final entry in failures.entries)
            entry.key: {
              'count': entry.value.count,
              'message': entry.value.message,
              'at': entry.value.at
            }
        },
        'regions': [for (final region in regions) region.toJson()],
        'checks': [for (final check in checks) check.toJson()],
        'findings': findings,
        'suggestion': suggestion,
        'elaborationMilliseconds': elaboration.inMilliseconds,
        'reusedDiscovery': reusedDiscovery,
        'workMilliseconds': work.inMilliseconds,
        'reusedStimuli': reusedStimuli,
        'reusedLeanTranslations': reusedLeanTranslations,
      };

  /// A report as [toJson] wrote it.
  factory ComponentReport.fromJson(Map<String, dynamic> json) {
    List<String> strings(Object? list) => (list! as List).cast<String>();
    final report =
        ComponentReport(json['name'] as String, json['library'] as String)
          ..how = json['how'] as String
          ..obstacle = json['obstacle'] as String?
          ..built = json['built'] as int
          ..rejected = json['rejected'] as int
          ..failed = json['failed'] as int
          ..elaboration =
              Duration(milliseconds: json['elaborationMilliseconds'] as int)
          ..reusedDiscovery = json['reusedDiscovery'] as bool? ?? false
          ..work = Duration(milliseconds: json['workMilliseconds'] as int)
          ..reusedStimuli = json['reusedStimuli'] as int? ?? 0
          ..reusedLeanTranslations =
              json['reusedLeanTranslations'] as int? ?? 0;
    report.partOf.addAll(strings(json['partOf']));
    report.parts.addAll(strings(json['parts']));
    report.findings.addAll(strings(json['findings']));
    for (final knob in (json['knobs'] as List).cast<Map<String, dynamic>>()) {
      final kind = knob['kind'] as String;
      // A choice can have a numeric-looking label, such as "01".
      Object valueOf(String value) => switch (kind) {
            'number' || 'width' || 'length' => int.tryParse(value) ?? value,
            'toggle' => bool.tryParse(value) ?? value,
            _ => value,
          };
      List<Object> values(String key) => [
            for (final value in strings(knob[key])) valueOf(value)
          ];
      report.knobs[knob['path'] as String] = KnobReport(
          knob['path'] as String, kind, valueOf(knob['start'] as String))
        ..accepted.addAll(values('accepted'))
        ..rejected.addAll(values('rejected'))
        ..failed.addAll(values('failed'));
    }
    (json['failures'] as Map<String, dynamic>).forEach((kind, failure) {
      final entry = failure as Map<String, dynamic>;
      report.failures[kind] = (
        count: entry['count'] as int,
        message: entry['message'] as String,
        at: entry['at'] as String
      );
    });
    for (final region
        in (json['regions'] as List).cast<Map<String, dynamic>>()) {
      report.regions.add(RegionReport(
          points: region['points'] as int,
          representative: region['representative'] as String,
          extent: (region['extent'] as Map).cast<String, String>(),
          constant: region['constant'] as int,
          linear: region['linear'] as int,
          exponential: region['exponential'] as int,
          unexplained: region['unexplained'] as int,
          tested: region['tested'] as int));
    }
    for (final check in (json['checks'] as List).cast<Map<String, dynamic>>()) {
      report.checks.add(CheckReport(
          check['what'] as String,
          check['at'] as String,
          check['role'] as String,
          check['stimulus'] as String,
          CheckOutcome.values.byName(check['outcome'] as String),
          detail: check['detail'] as String,
          time: Duration(milliseconds: check['milliseconds'] as int),
          reused: check['reused'] as bool));
    }
    return report;
  }

  /// Notes in each of [reports] the others within whose instances its
  /// class was seen, and returns them. To be called on the reports of
  /// every class together, as when several processes each explored some.
  static List<ComponentReport> relate(List<ComponentReport> reports) {
    final byName = {for (final report in reports) report.name: report};
    for (final report in reports) {
      for (final part in report.parts) {
        final contained = byName[part];
        if (contained != null && contained != report) {
          contained.partOf.add(report.name);
        }
      }
    }
    return reports;
  }

  static String _seconds(Duration time) =>
      '${(time.inMilliseconds / 1000).toStringAsFixed(1)} s';

  static String _values(List<Object> values) {
    if (values.isEmpty) {
      return '';
    }
    if (values.every((value) => value is int)) {
      // Runs of consecutive numbers as ranges.
      final numbers = values.cast<int>().toSet().toList()..sort();
      final runs = <String>[];
      var start = numbers.first;
      var last = start;
      for (final number in [...numbers.skip(1), null]) {
        if (number != null && number == last + 1) {
          last = number;
          continue;
        }
        runs.add(start == last ? '$start' : '$start to $last');
        if (number != null) {
          start = last = number;
        }
      }
      return runs.join(', ');
    }
    return values.map((value) => '$value'.split('.').last).join(', ');
  }

  /// The report as a page of Markdown.
  String toMarkdown() {
    final page = StringBuffer()
      ..writeln('# $name')
      ..writeln()
      ..writeln('`$library`')
      ..writeln()
      ..writeln('| | |')
      ..writeln('| --- | --- |')
      ..writeln('| Built | $how |');
    if (obstacle != null) {
      page.writeln('| In the way of building it from its signature | '
          '$obstacle |');
    }
    if (partOf.isNotEmpty) {
      page.writeln('| Seen as a part of | ${partOf.join(', ')} |');
    }
    if (examined) {
      page
        ..writeln('| Configurations tried | $built built, $rejected rejected '
            'by the constructor, $failed ended in another error |')
        ..writeln('| Regions | ${regions.length} |')
        ..writeln('| Checks | ${[
          for (final entry in outcomes.entries)
            '${entry.value} ${entry.key.text}'
        ].join(', ')} |')
        ..writeln('| Time | ${_seconds(elaboration)} building '
            'configurations, ${_seconds(work)} on checks not known from an '
            'earlier run |');
      if (reusedStimuli > 0) {
        page.writeln('| ROHD stimuli reused | $reusedStimuli |');
      }
      if (reusedDiscovery) {
        page.writeln('| Configuration discovery | reused |');
      }
      if (reusedLeanTranslations > 0) {
        page.writeln('| Lean translations reused | $reusedLeanTranslations |');
      }
    }
    page
      ..writeln('| What would show most | $suggestion |')
      ..writeln();

    if (findings.isNotEmpty) {
      page.writeln('## Findings\n');
      for (final finding in findings) {
        page.writeln('- $finding');
      }
      page.writeln();
    }

    if (knobs.isNotEmpty) {
      page
        ..writeln('## Parameters\n')
        ..writeln('Each was varied by itself from the first configuration '
            'that was accepted. These are the values tried, not the limits '
            'of what the component supports.\n')
        ..writeln('| Parameter | Kind | Began at | Built at | Rejected at | '
            'Another error at |')
        ..writeln('| --- | --- | --- | --- | --- | --- |');
      for (final knob in knobs.values) {
        page.writeln('| `${knob.path}` | ${knob.kind} | '
            '${'${knob.start}'.split('.').last} | ${_values(knob.accepted)} | '
            '${_values(knob.rejected)} | ${_values(knob.failed)} |');
      }
      page.writeln();
    }

    if (failures.isNotEmpty) {
      page
        ..writeln('## Errors that are not rejections\n')
        ..writeln('| Error | Configurations | For example | At |')
        ..writeln('| --- | --- | --- | --- |');
      for (final entry in failures.entries) {
        page.writeln('| `${entry.key}` | ${entry.value.count} | '
            '${entry.value.message.replaceAll('|', r'\|')} | '
            '${entry.value.at} |');
      }
      page.writeln();
    }

    if (regions.isNotEmpty) {
      page
        ..writeln('## Regions\n')
        ..writeln('In a region the generator wrote the same kinds of '
            'statement at every configuration, and every number in them is '
            'constant, an exact linear function of the parameters, or one '
            'of the parameters and of two to the power of each, except '
            'those that follow no such law.\n')
        ..writeln('| Region | Configurations | Examined at | Extent | '
            'Numbers constant | Linear | With a power of two | '
            'Following no law | Laws tested on |')
        ..writeln('| --- | --- | --- | --- | --- | --- | --- | --- | --- |');
      for (final (index, region) in regions.indexed) {
        page.writeln('| ${index + 1} | ${region.points} | '
            '${region.representative} | '
            '${[
          for (final entry in region.extent.entries)
            '`${entry.key}` ${entry.value}'
        ].join('; ')} | '
            '${region.constant} | ${region.linear} | ${region.exponential} | '
            '${region.unexplained} | '
            '${region.tested} more |');
      }
      page.writeln();
    }

    if (checks.isNotEmpty) {
      page
        ..writeln('## Checks\n')
        ..writeln("Each compares ROHD's simulation with something else, on "
            'inputs made up from the ports alone.\n')
        ..writeln('| Compared with | Region | At | Inputs | Result | Time |')
        ..writeln('| --- | --- | --- | --- | --- | --- |');
      for (final check in checks) {
        final result = check.detail.isEmpty
            ? check.outcome.text
            : '${check.outcome.text}: '
                '${check.detail.replaceAll('|', r'\|').replaceAll('\n', ' ')}';
        page.writeln('| ${check.what} | ${check.role} | ${check.at} | '
            '${check.stimulus} | $result | '
            '${check.reused ? 'known' : _seconds(check.time)} |');
      }
      page.writeln();
    }
    return page.toString();
  }

  /// Writes a page for each of [reports] in [directory], with an index and
  /// `exploration.json` holding all of them, and returns the index.
  static File write(List<ComponentReport> reports, Directory directory,
      {String title = 'Components explored'}) {
    directory.createSync(recursive: true);
    for (final report in reports) {
      File('${directory.path}/${report.name}.md')
          .writeAsStringSync(report.toMarkdown());
    }
    File('${directory.path}/exploration.json').writeAsStringSync(
        const JsonEncoder.withIndent(' ')
            .convert([for (final report in reports) report.toJson()]));

    int count(bool Function(ComponentReport report) test) =>
        reports.where(test).length;
    int checks(CheckOutcome outcome) =>
        reports.fold(0, (sum, report) => sum + (report.outcomes[outcome] ?? 0));
    final obstacles = <String, int>{};
    for (final report in reports) {
      if (!report.fromSignature && report.obstacle != null) {
        final kind = report.obstacle!.split(' at ').first.split(':').first;
        obstacles[kind] = (obstacles[kind] ?? 0) + 1;
      }
    }
    final page = StringBuffer()
      ..writeln('# $title\n')
      ..writeln('| | |')
      ..writeln('| --- | --- |')
      ..writeln('| Classes of module | ${reports.length} |')
      ..writeln('| Built from the signature alone | '
          '${count((report) => report.fromSignature)} |')
      ..writeln('| Built from an example | '
          '${count((report) => report.examined && !report.fromSignature)} |')
      ..writeln('| Not built, but seen as a part of another | '
          '${count((report) => !report.examined && report.partOf.isNotEmpty)} '
          '|')
      ..writeln('| Not examined at all | '
          '${count((report) => !report.examined && report.partOf.isEmpty)} |')
      ..writeln('| Regions | '
          '${reports.fold(0, (sum, report) => sum + report.regions.length)} |')
      ..writeln('| Configurations built | '
          '${reports.fold(0, (sum, report) => sum + report.built)} |');
    final reusedDiscovery = count((report) => report.reusedDiscovery);
    if (reusedDiscovery > 0) {
      page.writeln('| Classes with recorded discovery | $reusedDiscovery |');
    }
    for (final outcome in CheckOutcome.values) {
      page.writeln('| Checks: ${outcome.text} | ${checks(outcome)} |');
    }
    page
      ..writeln('| Classes with a finding | '
          '${count((report) => report.findings.isNotEmpty)} |')
      ..writeln()
      ..writeln('## What stood in the way of the signature\n')
      ..writeln('| Obstacle | Classes |')
      ..writeln('| --- | --- |');
    for (final entry in obstacles.entries.toList()
      ..sort((a, b) => b.value.compareTo(a.value))) {
      page.writeln('| ${entry.key} | ${entry.value} |');
    }
    page
      ..writeln()
      ..writeln('## Components\n')
      ..writeln('| Component | Built | Regions | Checks | Findings |')
      ..writeln('| --- | --- | --- | --- | --- |');
    for (final report in reports) {
      page.writeln('| [${report.name}](${report.name}.md) | ${report.how} | '
          '${report.regions.length} | '
          '${[
        for (final entry in report.outcomes.entries)
          '${entry.value} ${entry.key.text}'
      ].join(', ')} | ${report.findings.length} |');
    }
    return File('${directory.path}/README.md')
      ..writeAsStringSync(page.toString());
  }
}
