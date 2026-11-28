// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// module_shape_test.dart
// Tests of the shape of generated hardware and of dividing configurations
// into regions by it.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:rohd/src/exploration/module_shape.dart';
import 'package:rohd/src/exploration/regions.dart';
import 'package:test/test.dart';

import 'exploration_test_modules.dart';

Future<ModuleShape> _shape(int width, int stages,
    {ChainOperation operation = ChainOperation.and}) async {
  final module =
      Chain(Logic(width: width), stages: stages, operation: operation);
  await module.build();
  return ModuleShape(module);
}

void main() {
  test('the shape is what is left without numbers, names and repetition',
      () async {
    final small = await _shape(4, 2);
    final large = await _shape(9, 6);
    expect(large.fingerprint, small.fingerprint);
    expect(large.kinds.map((kind) => kind.text),
        small.kinds.map((kind) => kind.text));

    // The stages are one kind of statement, as many times as there are.
    int stages(ModuleShape shape) =>
        shape.kinds.singleWhere((kind) => kind.text == '& I').count;
    expect(stages(small), 2);
    expect(stages(large), 6);

    // A width is a number taken out, and kept.
    final declared =
        small.kinds.firstWhere((kind) => kind.text == 'input logic [N:N] I');
    expect(declared.greatest.first, 3);
    expect(
        large.kinds
            .firstWhere((kind) => kind.text == 'input logic [N:N] I')
            .greatest
            .first,
        8);

    final other = await _shape(4, 2, operation: ChainOperation.xor);
    expect(other.fingerprint, isNot(small.fingerprint));
  });

  test('numbers in SystemVerilog are read with their widths', () {
    final shape = ModuleShape.ofSystemVerilog('''
assign a = 8'h2a; // a comment with 99 in it
assign b = 4'bxx01;
assign a = 12'd7;
''');
    expect(shape.kinds.map((kind) => kind.text),
        ['assign I = K', 'assign I = Kx']);
    final known = shape.kinds.first;
    expect(known.count, 2);
    // Width, length of the value, and the value.
    expect(known.least, [8, 3, 7]);
    expect(known.greatest, [12, 6, 42]);
    expect(known.sum, [20, 9, 49]);
  });

  test('regions hold the configurations of one design', () async {
    final points = <ShapedPoint<String>>[];
    for (var width = 3; width <= 7; width++) {
      for (var stages = 1; stages <= 8; stages++) {
        points.add(ShapedPoint(
            '$width by $stages', [width, stages], await _shape(width, stages)));
      }
    }
    final regions = Region.find(points);

    // The number of bits to count the stages is no linear function of
    // them, so each of its values is a region: 1, 2 to 3, 4 to 7, and 8.
    expect(regions.map((region) => region.extent[1]), [
      (least: 1, greatest: 1),
      (least: 2, greatest: 3),
      (least: 4, greatest: 7),
      (least: 8, greatest: 8)
    ]);
    for (final region in regions) {
      expect(region.unexplained, isEmpty);
      expect(region.extent[0], (least: 3, greatest: 7));
      expect(region.representative.coordinates.first, 3);
    }
    final middle = regions[2];
    expect(middle.points, hasLength(20));
    expect(middle.representative.point, '3 by 4');
    expect(middle.edges.map((edge) => edge.point),
        containsAll(['7 by 4', '3 by 7']));
    expect(middle.linear, greaterThan(0));
    // Three points determine a law in two parameters.
    expect(middle.tested, 17);
  });

  test('a choice that is not a number is its own region', () async {
    final regions = Region.find([
      for (final operation in ChainOperation.values)
        for (var width = 3; width <= 6; width++)
          ShapedPoint('${operation.name} $width', [width],
              await _shape(width, 2, operation: operation),
              choices: operation.name)
    ]);
    expect(regions.map((region) => region.representative.point),
        unorderedEquals(['and 3', 'xor 3']));
  });

  test('a number that doubles with a parameter follows a law', () async {
    // A decoder: as many outputs as two to the power of the width.
    Future<ModuleShape> decoder(int width) async {
      final lines = [
        for (var value = 0; value < 1 << width; value++)
          "assign y[$value] = a == $width'd$value;"
      ];
      return ModuleShape.ofSystemVerilog(lines.join('\n'));
    }

    final region = Region.find([
      for (var width = 2; width <= 8; width++)
        ShapedPoint(width, [width], await decoder(width))
    ]).single;
    expect(region.exponential, greaterThan(0));
    expect(region.unexplained, isEmpty);
  });
}
