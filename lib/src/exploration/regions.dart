// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// regions.dart
// Dividing the configurations of a generator into regions in each of which
// it produces one design, up to numbers that follow laws.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/src/exploration/module_shape.dart';

/// A configuration of a generator at which it produced hardware: the value
/// of each parameter that is a number, the values of those that are not,
/// and the shape of what was produced.
class ShapedPoint<T> {
  /// What this point is to its user, such as the arguments of a
  /// constructor.
  final T point;

  /// The parameters that are numbers, in an order that is the same for
  /// every point of a generator.
  final List<int> coordinates;

  /// The parameters that are not numbers, such as a choice among kinds,
  /// described so that equal choices are equal text.
  final String choices;

  /// The shape of the hardware produced.
  final ModuleShape shape;

  /// A point at [coordinates] and [choices] with hardware of [shape].
  ShapedPoint(this.point, this.coordinates, this.shape, {this.choices = ''});

  /// How large the configuration is: the sum of its coordinates.
  int get size => coordinates.fold(0, (sum, value) => sum + value);
}

/// Configurations at which a generator produces the same design, up to
/// numbers that are constant or follow a law in the parameters.
///
/// Such numbers are widths, indices and counts of repeated parts. The laws
/// looked for are exact: a linear function of the parameters, and failing
/// that a linear function of the parameters and of two to the power of
/// each, as the size of a decoder is. A number that follows neither, such
/// as the number of bits needed to count to a parameter, takes one value
/// throughout a region: regions are divided until that is so, or until
/// [unexplained] says what is left.
class Region<T> {
  /// The points found in this region, smallest first.
  final List<ShapedPoint<T>> points;

  /// How many of the shape's numbers are the same at every point.
  final int constant;

  /// How many of the shape's numbers vary as a linear function of the
  /// parameters.
  final int linear;

  /// How many vary as a linear function of the parameters and of two to
  /// the power of each, and not of the parameters alone.
  final int exponential;

  /// The numbers of the shape that neither are constant nor follow a linear
  /// law here, and by which the region was not divided: they take too many
  /// values for each to be a region.
  final List<String> unexplained;

  /// How many points the laws were tested on beyond those that determine
  /// them. With none, the points fit a law whatever the generator does.
  final int tested;

  /// The numbers by which regions were divided to make this one, each with
  /// which of its values, counted from zero, it has here.
  final Map<String, int> derived;

  Region._(this.points, this.constant, this.linear, this.exponential,
      this.unexplained, this.tested, this.derived);

  /// The smallest point, at which to examine the design.
  ShapedPoint<T> get representative => points.first;

  /// The points at the least and greatest value of each parameter within
  /// the region, apart from the [representative].
  List<ShapedPoint<T>> get edges {
    final edges = <ShapedPoint<T>>[];
    for (var axis = 0; axis < representative.coordinates.length; axis++) {
      for (final sign in const [1, -1]) {
        var edge = points.first;
        for (final point in points) {
          if (sign * point.coordinates[axis] > sign * edge.coordinates[axis]) {
            edge = point;
          }
        }
        if (!identical(edge, representative) && !edges.contains(edge)) {
          edges.add(edge);
        }
      }
    }
    return edges;
  }

  /// The least and greatest value of each parameter among the [points].
  List<({int least, int greatest})> get extent => [
        for (var axis = 0; axis < representative.coordinates.length; axis++)
          (
            least: points
                .map((point) => point.coordinates[axis])
                .reduce((a, b) => a < b ? a : b),
            greatest: points
                .map((point) => point.coordinates[axis])
                .reduce((a, b) => a > b ? a : b),
          )
      ];

  /// Divides [points] into regions.
  ///
  /// Points of different shape, or that differ in a parameter that is not a
  /// number, are in different regions. Points alike in those are divided
  /// further by the value of a number that follows no linear law, when it
  /// takes few enough values that each could be a region.
  static List<Region<T>> find<T>(List<ShapedPoint<T>> points) {
    final groups = <String, List<ShapedPoint<T>>>{};
    for (final point in points) {
      groups
          .putIfAbsent('${point.shape.fingerprint} ${point.choices}', () => [])
          .add(point);
    }
    final regions = <Region<T>>[];
    for (final group in groups.values) {
      _divide(group, const {}, regions);
    }
    return regions
      ..sort((a, b) => a.representative.size.compareTo(b.representative.size));
  }

  static void _divide<T>(List<ShapedPoint<T>> points, Map<String, int> derived,
      List<Region<T>> regions) {
    final kinds = points.first.shape.kinds;
    final laws = _Laws([for (final point in points) point.coordinates]);
    // With two to the power of each parameter that is small enough at
    // every point for that to be a number worth having.
    final small = [
      for (var axis = 0; axis < points.first.coordinates.length; axis++)
        if (points.every((point) =>
            point.coordinates[axis] >= 0 && point.coordinates[axis] <= 24))
          axis
    ];
    final powers = _Laws([
      for (final point in points)
        [
          ...point.coordinates,
          for (final axis in small) 1 << point.coordinates[axis]
        ]
    ]);
    var constant = 0;
    var linear = 0;
    var exponential = 0;

    // Each number that follows no law: what it is, and its value at each
    // point, by which the points could be divided.
    final lawless = <({String what, List<int> values})>[];

    // Notes one number, by its value or values at each point.
    void note(String what, List<List<int>> series, {List<int>? otherwise}) {
      if (series
          .every((values) => values.every((value) => value == values.first))) {
        constant++;
      } else if (series.every(laws.fits) ||
          (otherwise != null && laws.fits(otherwise))) {
        linear++;
      } else if (powers.rank < points.length && series.every(powers.fits)) {
        exponential++;
      } else {
        lawless.add((
          what: what,
          values: [
            for (var index = 0; index < points.length; index++)
              Object.hashAll(series.map((values) => values[index]))
          ]
        ));
      }
    }

    for (var kind = 0; kind < kinds.length; kind++) {
      List<int> across(int Function(ShapeKind kind) value) =>
          [for (final point in points) value(point.shape.kinds[kind])];
      final text = kinds[kind].text;
      final counts = across((kind) => kind.count);
      note('how many of: $text', [counts]);
      final steady = counts.every((count) => count == counts.first);
      for (var place = 0; place < kinds[kind].least.length; place++) {
        // The least and greatest of a run of indices are linear. Where one
        // kind covers several numbers, each linear, their sum is.
        note(
            'number ${place + 1} of: $text',
            [
              across((kind) => kind.least[place]),
              across((kind) => kind.greatest[place])
            ],
            otherwise: steady ? across((kind) => kind.sum[place]) : null);
      }
    }

    // The lawless number with the fewest values is the likeliest to be one
    // derived quantity that others follow.
    int distinct(({String what, List<int> values}) number) =>
        number.values.toSet().length;
    lawless.sort((a, b) => distinct(a).compareTo(distinct(b)));
    if (lawless.isNotEmpty && distinct(lawless.first) * 2 <= points.length) {
      final by = lawless.first;
      final parts = <int, List<ShapedPoint<T>>>{};
      for (final (index, point) in points.indexed) {
        parts.putIfAbsent(by.values[index], () => []).add(point);
      }
      for (final (index, part) in parts.values.indexed) {
        _divide(part, {...derived, by.what: index}, regions);
      }
      return;
    }

    regions.add(Region._(
        [...points]..sort((a, b) => a.size.compareTo(b.size)),
        constant,
        linear,
        exponential,
        [for (final number in lawless) number.what],
        points.length - laws.rank,
        derived));
  }
}

/// Whether numbers observed at some points are an exact linear function,
/// with a constant term, of the coordinates of the points.
class _Laws {
  /// Combinations of the points at which any linear function comes to
  /// zero: one row for each point beyond those that determine a law.
  final List<List<BigInt>> _relations = [];

  /// How many points determine a law: the rank of the coordinates.
  late final int rank;

  _Laws(List<List<int>> coordinates) {
    // Each row is a point's coordinates and one, then which points it is a
    // combination of. Rows are reduced without division.
    final width = coordinates.isEmpty ? 1 : coordinates.first.length + 1;
    final count = coordinates.length;
    final rows = [
      for (final (index, point) in coordinates.indexed)
        [
          ...point.map(BigInt.from),
          BigInt.one,
          for (var other = 0; other < count; other++)
            if (other == index) BigInt.one else BigInt.zero
        ]
    ];
    var pivots = 0;
    for (var column = 0; column < width && pivots < count; column++) {
      final pivot =
          rows.indexWhere((row) => row[column] != BigInt.zero, pivots);
      if (pivot < 0) {
        continue;
      }
      final chosen = rows.removeAt(pivot);
      rows.insert(pivots, chosen);
      for (var index = pivots + 1; index < count; index++) {
        final row = rows[index];
        final factor = row[column];
        if (factor == BigInt.zero) {
          continue;
        }
        for (var entry = 0; entry < row.length; entry++) {
          row[entry] = row[entry] * chosen[column] - chosen[entry] * factor;
        }
        final common = row.fold(BigInt.zero, (gcd, entry) => gcd.gcd(entry));
        if (common > BigInt.one) {
          for (var entry = 0; entry < row.length; entry++) {
            row[entry] ~/= common;
          }
        }
      }
      pivots++;
    }
    rank = pivots;
    for (final row in rows.skip(pivots)) {
      _relations.add(row.sublist(width));
    }
  }

  /// Whether [values], one for each point, are a linear function of the
  /// coordinates.
  bool fits(List<int> values) => _relations.every((relation) {
        var sum = BigInt.zero;
        for (var index = 0; index < values.length; index++) {
          if (relation[index] != BigInt.zero) {
            sum += relation[index] * BigInt.from(values[index]);
          }
        }
        return sum == BigInt.zero;
      });
}
