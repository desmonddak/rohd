// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// waveform_data_service_test.dart
// Tests for the in-memory DevTools waveform data service.
//
// 2026 November 6
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:convert';

import 'package:rohd/rohd.dart';
import 'package:rohd_hierarchy/rohd_hierarchy.dart';
import 'package:test/test.dart';

class _WaveformDataServiceModule extends Module {
  _WaveformDataServiceModule(Logic data) {
    data = addInput('data', data, width: data.width);
    addOutput('result', width: data.width) <= ~data;
  }
}

void main() {
  tearDown(() async {
    await Simulator.reset();
    WaveformDataService.instance.clear();
  });

  test('initializes and records waveform data without VM extensions', () async {
    final input = Logic(name: 'input');
    final module = _WaveformDataServiceModule(input);
    await module.build();

    WaveformDataService.init(module);
    expect(WaveformDataService.instance.startRecording(), isTrue);

    input.inject(1);
    await Simulator.tick();

    final snapshot = jsonDecode(
      WaveformDataService.instance.getSnapshotJSON(Simulator.time),
    ) as Map<String, dynamic>;
    expect(WaveformDataService.instance.isInitialized, isTrue);
    expect(snapshot['signals'], isNotEmpty);
  });

  // Exercise validation and listener ownership independently of file dumping.
  test('validates addresses and owns recording listeners', () async {
    final service = WaveformDataService.instance;
    final uninitialized =
        jsonDecode(service.structureJSON) as Map<String, dynamic>;
    expect(uninitialized['status'], 'fail');
    expect(
        () => service.valueAtAddress(OccurrenceAddress.root), throwsStateError);

    final input = Logic(name: 'input', width: 4)..put(3);
    final module = _WaveformDataServiceModule(input);
    await module.build();
    WaveformDataService.init(module);

    final signalId =
        service.signalAddressMap.keys.firstWhere((id) => id.endsWith('/data'));
    final address =
        OccurrenceAddress.fromDotString(service.signalAddressMap[signalId]!);
    expect(service.valueAtAddress(address).value, '0x3');
    expect(
        () => service.valueAtAddress(address, time: -1), throwsArgumentError);
    expect(() => service.valueAtAddress(OccurrenceAddress.fromDotString('999')),
        throwsStateError);

    expect(service.startRecording(), isTrue);
    expect(service.startRecording(), isFalse);
    expect(service.isRecording, isTrue);
    expect(service.debugGetSignalLogicMap()[signalId], isNotNull);
    expect(service.debugGetAddressToIdMap()[address.toDotString()], signalId);
    service
      ..stopRecording()
      ..stopRecording();
    expect(service.isRecording, isFalse);
  });

  // Use deterministic manual samples to cover every in-memory query shape.
  test('serves full and compact in-memory waveform queries', () async {
    final input = Logic(name: 'input', width: 4)..put(3);
    final module = _WaveformDataServiceModule(input);
    await module.build();
    WaveformDataService.init(module);

    final service = WaveformDataService.instance;
    final signalId =
        service.signalAddressMap.keys.firstWhere((id) => id.endsWith('/data'));
    final address = service.signalAddressMap[signalId]!;
    service
      ..recordChange(signalId, 10, '0xA')
      ..recordChange(signalId, 10, '0xB')
      ..recordChange(signalId, 20, '0xC')
      ..recordChange('orphan', 12, '1')
      ..recordLogicChange(Logic(), 30);

    expect(service.currentTime, 20);
    expect(service.totalValueChanges, 3);
    expect(
        service
            .valueAtAddress(OccurrenceAddress.fromDotString(address), time: 5)
            .value,
        'x');
    final sampled = service
        .valueAtAddress(OccurrenceAddress.fromDotString(address), time: 15);
    expect(sampled.value, '0xB');
    expect(sampled.sampleTime, 10);

    final structure = jsonDecode(service.structureJSON) as Map<String, dynamic>;
    expect(structure['modules'], isNotEmpty);
    expect(jsonDecode(service.signalIdsJSON), contains(signalId));
    expect(jsonDecode(service.signalMetadataJSON), isNotEmpty);

    final waveformsJson =
        service.getWaveformsJSON(jsonEncode([signalId, 'missing']), 10, -1);
    final waveforms = jsonDecode(waveformsJson) as List<dynamic>;
    expect((waveforms.first as Map<String, dynamic>)['data'], hasLength(2));
    expect((waveforms.last as Map<String, dynamic>)['data'], isEmpty);

    final since =
        jsonDecode(service.getDataSinceJSON(jsonEncode([signalId]), 20))
            as List<dynamic>;
    final sinceData =
        (since.single as Map<String, dynamic>)['data'] as List<dynamic>;
    expect(sinceData, hasLength(1));
    final timepoints = jsonDecode(service.getDataWithTimepointsJSON(
        jsonEncode({signalId: '10', 'orphan': 0}))) as List<dynamic>;
    expect((timepoints.first as Map<String, dynamic>)['data'], hasLength(1));

    final snapshot =
        jsonDecode(service.getSnapshotJSON(15)) as Map<String, dynamic>;
    final snapshotSignals = snapshot['signals'] as Map<String, dynamic>;
    expect((snapshotSignals[signalId] as Map<String, dynamic>)['value'], '0xB');
    expect(
        (snapshotSignals['orphan'] as Map<String, dynamic>)['name'], 'orphan');

    final dictionary =
        jsonDecode(service.getSignalDictionaryJSON()) as Map<String, dynamic>;
    expect(dictionary['signals'], isNotEmpty);
    final compactSnapshot =
        jsonDecode(service.getSnapshotCompactJSON(15)) as Map<String, dynamic>;
    expect((compactSnapshot['v'] as Map<String, dynamic>)[address], '0xB');

    final compact = jsonDecode(service.getWaveformsCompactJSON(
        jsonEncode([address, '999']), 10, -1)) as List<dynamic>;
    expect(compact, hasLength(1));
    expect((compact.single as Map<String, dynamic>)['d'], hasLength(2));
    final compactTimepoints = jsonDecode(
        service.getDataWithTimepointsCompactJSON(
            jsonEncode({address: '10', '999': 0}))) as List<dynamic>;
    expect(compactTimepoints, hasLength(1));
    expect(
        (compactTimepoints.single as Map<String, dynamic>)['d'], hasLength(1));
    expect(service.debugGetSignalData()[signalId], hasLength(2));
  });
}
