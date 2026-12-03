// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// parameter_space.dart
// Declares parameter-space coverage and checks generated hardware bindings.
// Adapted from the ROHD-HCL parameter-space pilot.
//
// 2026 December 1
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/src/formal/lean_checks.dart';

/// How the proved regions of a [ParameterSpace] cover a parameter.
enum ParameterCoverage {
  /// One definition and a theorem quantified over the parameter.
  symbolic,

  /// A recursive specification proved by induction, with each built
  /// structure bound separately to it.
  inductive,

  /// Finitely many values, each covered separately.
  enumerated,
}

/// A component parameter and how the proved regions cover its values.
class ComponentParameter {
  /// The parameter's name.
  final String name;

  /// Its domain, in words.
  final String domain;

  /// How its values are covered.
  final ParameterCoverage coverage;

  /// Declares a parameter.
  const ComponentParameter(this.name, this.domain, this.coverage);
}

/// A declared part of a parameter space, with a proof binding or a gap.
///
/// Predicates and theorem names are declarations, not proofs that the
/// regions exhaust the legal configurations or that a Dart generator
/// produces the same structure throughout them.
class ParameterRegion<Configuration> {
  /// The region's name.
  final String name;

  /// Whether a configuration belongs to this region.
  // ignore: unsafe_variance
  final bool Function(Configuration configuration) contains;

  /// The general theorems that [binding] must instantiate or establish.
  final List<String> theorems;

  /// Checks tying the built hardware to [theorems].
  ///
  /// Symbolic axes must retain their parameters rather than substitute a
  /// representative value. Inductive axes bind each built structure to the
  /// general recursive model. The caller must actually reference the stated
  /// theorems in these checks; their names alone establish nothing.
  // ignore: unsafe_variance
  final Future<LeanChecks> Function(Configuration configuration)? binding;

  /// Why this region is not covered.
  final String? gap;

  /// Declares a region covered by general [theorems] and checked bindings.
  const ParameterRegion.proved(this.name,
      {required this.contains,
      required this.theorems,
      required Future<LeanChecks> Function(Configuration configuration)
          this.binding})
      : gap = null;

  /// Declares an uncovered region and its reason.
  const ParameterRegion.gap(this.name,
      {required this.contains, required String this.gap})
      : theorems = const [],
        binding = null;

  /// Whether the region supplies a proof binding.
  bool get isProved => binding != null;
}

/// The result of binding one configuration to its region's theorems.
///
/// [ParameterSpace.certify] does not certify unseen Dart-generated
/// structures merely because their configurations satisfy a predicate.
typedef ParameterCertificate = ({
  String component,
  String region,
  bool covered,
  String? gap,
  List<String> theorems,
  bool reused,
  Duration time,
});

/// Declared parameter regions and checked bindings for a component.
///
/// Shape discovery and checks at representative points do not prove a
/// region. A general theorem does, subject to a checked binding for each
/// distinct generated structure. Symbolic widths can share that binding
/// through the existing content-addressed Lean ledger.
///
/// Certification always needs a theorem. Use `checkCompletely` separately
/// for a finite obligation: enumerating one configuration does not cover
/// a region with unbounded parameters.
class ParameterSpace<Configuration> {
  /// The component's name.
  final String component;

  /// Its parameters.
  final List<ComponentParameter> parameters;

  /// Nonoverlapping regions, including explicit gaps.
  final List<ParameterRegion<Configuration>> regions;

  /// Declares a component's parameter space.
  const ParameterSpace(this.component,
      {required this.parameters, required this.regions});

  /// Finds the region of [configuration], or null outside the declared
  /// space. Overlapping regions are an error, not a choice of proof.
  ParameterRegion<Configuration>? regionOf(Configuration configuration) {
    final found =
        regions.where((region) => region.contains(configuration)).toList();
    if (found.length > 1) {
      throw StateError('$component: $configuration is in the regions '
          '${found.map((region) => region.name).join(' and ')}.');
    }
    return found.firstOrNull;
  }

  Future<LeanChecks> _binding(ParameterRegion<Configuration> region,
      Configuration configuration) async {
    if (region.theorems.isEmpty) {
      throw StateError('$component: ${region.name} declares no theorems.');
    }
    final checks = await region.binding!(configuration);
    if (checks.length == 0) {
      throw StateError(
          '$component: ${region.name} supplies no binding checks.');
    }
    return checks;
  }

  /// The exact stamped binding text, including generated definitions,
  /// libraries and toolchain. Equal text shares the same checked evidence.
  Future<String> structureOf(Configuration configuration) async {
    final region = regionOf(configuration);
    if (region == null || !region.isProved) {
      throw ArgumentError.value(
          configuration, 'configuration', 'Not in a proved region.');
    }
    return (await _binding(region, configuration)).standaloneTexts.join('\n');
  }

  /// Checks the binding of [configuration], or reports its explicit gap.
  ///
  /// Returns null if Lean is needed but unavailable, following
  /// [LeanChecks.build]'s skip/required-Lean policy. Rejected bindings
  /// return an uncovered certificate with Lean's diagnostic; they are
  /// never replaced by sampled simulation.
  Future<ParameterCertificate?> certify(Configuration configuration) async {
    final region = regionOf(configuration);
    if (region == null) {
      throw ArgumentError.value(
          configuration, 'configuration', 'Not a configuration of $component.');
    }
    if (!region.isProved) {
      return (
        component: component,
        region: region.name,
        covered: false,
        gap: region.gap,
        theorems: const <String>[],
        reused: false,
        time: Duration.zero,
      );
    }
    final checks = await _binding(region, configuration);
    final result = await checks.build();
    if (result == null) {
      return null;
    }
    return (
      component: component,
      region: region.name,
      covered: result.exitCode == 0,
      gap: result.exitCode == 0 ? null : result.output,
      theorems: region.theorems,
      reused: checks.outcomes.every((outcome) => outcome.reused),
      time: checks.outcomes.fold(Duration.zero, (sum, each) => sum + each.time),
    );
  }

  /// A report of the declared coverage and gaps.
  String describe() => [
        component,
        '  parameters:',
        for (final parameter in parameters)
          '    ${[
            parameter.name,
            parameter.domain,
            parameter.coverage.name
          ].join('; ')}',
        '  regions:',
        for (final region in regions)
          if (region.isProved) ...[
            '    proved: ${region.name}',
            for (final theorem in region.theorems) '      $theorem',
          ] else
            '    gap: ${region.name}: ${region.gap}',
      ].join('\n');
}
