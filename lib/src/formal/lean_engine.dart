// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_engine.dart
// A Lean process that stays running and has checks added to it, and a
// record on disk of the checks that have passed.
//
// 2026 November 25
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';
import 'dart:convert';
import 'dart:io';
import 'dart:typed_data';

import 'package:crypto/crypto.dart';
import 'package:rohd/src/formal/lean_project.dart';
import 'package:rohd/src/utilities/result_store.dart';

/// Something Lean reported about text added to a [LeanSession]: the line it
/// concerns, counted from the start of that text, whether it is an error
/// rather than a warning, and the message.
typedef LeanDiagnostic = ({int line, bool isError, String message});

/// One document open in a Lean file worker, to which Lean text is added at
/// the end.
///
/// A file worker is the process that Lean's language server runs for each
/// open file. It keeps the environment that the document has built so far
/// and elaborates only what is added, so each addition costs its own
/// elaboration and nothing for starting Lean, loading imports, or repeating
/// definitions that are already there. The document exists only in the
/// worker: nothing is written to disk.
///
/// The worker is run directly rather than through the server that an
/// editor talks to. That server would stand between this and the worker
/// relaying every message, and on starting reads the cross-reference index
/// of every Lean library, which costs several seconds of processor time
/// that a test has no use for.
class LeanSession {
  /// The modules the document imports. These are fixed when it is opened.
  final Set<String> imports;

  final Process _process;
  final String _uri;
  final Duration _timeout;

  final _buffer = BytesBuilder(copy: false);
  final _pending = <int, Completer<Map<String, dynamic>>>{};
  List<dynamic> _diagnostics = const [];
  var _requests = 0;
  var _version = 1;
  var _lines = 0;
  Object? _failure;

  static var _started = 0;

  LeanSession._(this._process, this._uri, this.imports, this._timeout) {
    _process.stdout.listen(_receive, onDone: () => _fail('Lean exited.'));
    // Lean's server logs to its error stream; it must be drained.
    final errors = StringBuffer();
    _process.stderr.transform(utf8.decoder).listen(errors.write);
    unawaited(_process.exitCode.then((code) {
      _fail('Lean exited with code $code.\n$errors');
    }));
  }

  /// Starts a Lean file worker through the Lake executable [lake] in the
  /// Lean project at [project], with a document that imports [imports] and
  /// then holds [preamble] (options, for instance).
  ///
  /// An addition that Lean has not finished elaborating within [timeout]
  /// fails and ends the session.
  static Future<LeanSession> start({
    required String lake,
    required Directory project,
    required Set<String> imports,
    String preamble = '',
    Duration timeout = const Duration(minutes: 30),
  }) async {
    final process = await Process.start(
      lake,
      // Lean waits a fifth of a second before reporting, to let someone
      // typing finish; nobody is typing.
      ['env', 'lean', '--worker', '-Dserver.reportDelayMs=0'],
      workingDirectory: project.path,
      environment: {
        'PATH': '${File(lake).parent.path}:${Platform.environment['PATH']}',
      },
    );
    final root = project.absolute.uri;
    final header = '${imports.map((module) => 'import $module\n').join()}'
        '\n$preamble\n';
    final session = LeanSession._(
        process,
        // The name need not exist; it places the document in the project.
        root.resolve('Session${pid}_${++_started}.lean').toString(),
        imports,
        timeout);
    // A worker takes these two messages from the server that starts it,
    // and answers neither.
    session
      .._send({
        'id': 0,
        'method': 'initialize',
        'params': {
          'processId': pid,
          'rootUri': root.toString(),
          'capabilities': <String, dynamic>{},
        },
      })
      .._notify('textDocument/didOpen', {
        'textDocument': {
          'uri': session._uri,
          'languageId': 'lean4',
          'version': session._version,
          'text': header,
        },
      });
    final problems = await session._elaborated(0);
    session._lines = '\n'.allMatches(header).length;
    final errors = problems.where((problem) => problem.isError);
    if (errors.isNotEmpty) {
      await session.close();
      throw StateError('Lean could not open a session importing $imports:\n'
          '${errors.map((error) => error.message).join('\n')}');
    }
    return session;
  }

  /// Adds [text], which must be whole Lean commands, to the end of the
  /// document, and completes with what Lean reports about it once Lean has
  /// elaborated it all.
  Future<List<LeanDiagnostic>> append(String text) {
    final addition = text.endsWith('\n') ? text : '$text\n';
    final start = _lines;
    _version++;
    _notify('textDocument/didChange', {
      'textDocument': {'uri': _uri, 'version': _version},
      'contentChanges': [
        {
          'range': {
            'start': {'line': start, 'character': 0},
            'end': {'line': start, 'character': 0},
          },
          'text': addition,
        }
      ],
    });
    _lines += '\n'.allMatches(addition).length;
    return _elaborated(start);
  }

  /// Ends the session and the Lean process.
  Future<void> close() async {
    _failure ??= 'The session was closed.';
    _process.kill();
    await _process.exitCode;
  }

  /// Waits for Lean to finish with the current version of the document and
  /// returns what it reported at or after line [from].
  Future<List<LeanDiagnostic>> _elaborated(int from) async {
    await _request(
        'textDocument/waitForDiagnostics', {'uri': _uri, 'version': _version});
    // Lean publishes everything it has to say about the document before it
    // answers that request.
    return [
      for (final diagnostic in _diagnostics.cast<Map<String, dynamic>>())
        if (_line(diagnostic) >= from)
          (
            line: _line(diagnostic) - from,
            isError: diagnostic['severity'] == 1,
            message: diagnostic['message'] as String,
          )
    ];
  }

  static int _line(Map<String, dynamic> diagnostic) {
    final range = diagnostic['range'] as Map<String, dynamic>;
    return (range['start'] as Map<String, dynamic>)['line'] as int;
  }

  void _fail(String reason) {
    _failure ??= reason;
    for (final waiting in _pending.values) {
      waiting.completeError(StateError('$_failure'));
    }
    _pending.clear();
  }

  void _send(Map<String, dynamic> message) {
    if (_failure != null) {
      throw StateError('$_failure');
    }
    final body = utf8.encode(jsonEncode({'jsonrpc': '2.0', ...message}));
    _process.stdin
      ..add(ascii.encode('Content-Length: ${body.length}\r\n\r\n'))
      ..add(body);
  }

  void _notify(String method, Map<String, dynamic> params) =>
      _send({'method': method, 'params': params});

  Future<Map<String, dynamic>> _request(
      String method, Map<String, dynamic> params) async {
    final id = ++_requests;
    final answer = Completer<Map<String, dynamic>>();
    _pending[id] = answer;
    _send({'id': id, 'method': method, 'params': params});
    final Map<String, dynamic> response;
    try {
      response = await answer.future.timeout(_timeout);
    } on TimeoutException {
      _failure ??= 'Lean did not answer $method within $_timeout.';
      _process.kill();
      throw StateError('$_failure');
    }
    if (response['error'] != null) {
      throw StateError('Lean answered $method with ${response['error']}');
    }
    return response;
  }

  /// Takes the messages that have arrived whole from [bytes] and what was
  /// left of earlier ones. Each is a header giving its length, a blank
  /// line, and that many bytes of JSON.
  void _receive(List<int> bytes) {
    _buffer.add(bytes);
    var data = _buffer.takeBytes();
    while (true) {
      final headerEnd = _find(data, const [13, 10, 13, 10]);
      if (headerEnd < 0) {
        break;
      }
      final header = ascii.decode(data.sublist(0, headerEnd));
      final length = int.parse(
          RegExp(r'Content-Length: *(\d+)', caseSensitive: false)
              .firstMatch(header)![1]!);
      final bodyStart = headerEnd + 4;
      if (data.length < bodyStart + length) {
        break;
      }
      _handle(
          jsonDecode(utf8.decode(data.sublist(bodyStart, bodyStart + length)))
              as Map<String, dynamic>);
      data = data.sublist(bodyStart + length);
    }
    _buffer.add(data);
  }

  static int _find(List<int> data, List<int> pattern) {
    for (var i = 0; i + pattern.length <= data.length; i++) {
      var matches = true;
      for (var j = 0; j < pattern.length && matches; j++) {
        matches = data[i + j] == pattern[j];
      }
      if (matches) {
        return i;
      }
    }
    return -1;
  }

  void _handle(Map<String, dynamic> message) {
    final method = message['method'];
    final id = message['id'];
    if (method == 'textDocument/publishDiagnostics') {
      final params = message['params'] as Map<String, dynamic>;
      if (params['uri'] == _uri) {
        _diagnostics = params['diagnostics'] as List<dynamic>;
      }
    } else if (method != null && id != null) {
      // A request from the worker to the server it takes this to be, which
      // may still arrive once the session is closed.
      if (_failure == null) {
        _send({'id': id, 'result': null});
      }
    } else if (method == null && id is int) {
      _pending.remove(id)?.complete(message);
    }
  }
}

/// A record, kept for each user and shared by every package and checkout, of
/// checks that Lean has passed, so that a check is run again only when it
/// has changed.
///
/// A check is recorded as the complete text of a Lean file that stands
/// alone: every definition it depends on and the check itself. It counts as
/// passed only if a record holds exactly that text, so nothing is assumed
/// about a check that differs in any way, and each record can be checked
/// again by running Lean on it. The text begins with a line from
/// [stampFor], naming the version of Lean and the contents of the
/// hand-written files that the check imports, so that changing any of
/// those sets the record aside, and changing a file that the check does not
/// import leaves it alone. The records are a [ResultStore] of the kind
/// `lean`.
///
/// A proof holds wherever it is checked, so a package may also keep, with
/// its sources, the checks its tests make that Lean has passed
/// ([LeanProject.provedRecord]). A check listed there is taken to have
/// passed where there is no record of it for the user, so that a new
/// checkout makes only the checks that have changed. Only the SHA-256 of
/// each text is kept, which stands for a check until all are made again:
/// `ROHD_IGNORE_CACHE=1` disregards this record as it does the user's.
/// `tool/validation/record_proofs.dart` writes it. It is not consulted by
/// a ledger given a root, nor while [ResultStore.rootOverride] is set,
/// which are for tests of the records themselves.
class LeanLedger {
  final ResultStore _store;

  final LeanProject _project;

  /// Whether the package's own record is consulted.
  final bool _usesProved;

  /// The package's record of checks that have passed, read when first
  /// wanted.
  late final Set<String> _proved = readProvedRecord(_project.provedRecord);

  /// How many lookups in this process were answered by the package's
  /// record of passed checks.
  static int provedHits = 0;

  /// What identifies the check that is the Lean file [text] in a package's
  /// record of passed checks.
  static String provedHash(String text) =>
      sha256.convert(utf8.encode(text)).toString();

  /// The hashes in [record], which has one to a line and comments that
  /// begin with `#`; none if there is no such file.
  static Set<String> readProvedRecord(File record) => record.existsSync()
      ? {
          for (final line in record.readAsLinesSync())
            if (line.trim().isNotEmpty && !line.startsWith('#')) line.trim()
        }
      : {};

  static final _collections = <String, File>{};

  /// Notes under the directory named by `ROHD_RECORD_PROOFS`, if any, that the
  /// check [text] has passed, for `tool/validation/record_proofs.dart`.
  static void _note(String text) {
    final collecting = Platform.environment['ROHD_RECORD_PROOFS'];
    if (collecting != null && collecting.isNotEmpty) {
      // Isolates share process-level file locks, so each needs its own file.
      _collections.putIfAbsent(collecting, () {
        final directory = Directory(collecting).createTempSync('collector_');
        return File('${directory.path}/passed.txt');
      }).writeAsStringSync('${provedHash(text)}\n', mode: FileMode.append);
    }
  }

  /// The stamp for each list of imports asked about so far.
  final Map<String, String> _stamps = {};

  /// The record for the Lean [project], kept under [root] or else
  /// [ResultStore.defaultRoot].
  ///
  /// The package's own record of passed checks is consulted too, unless
  /// [root] is given; [usesProvedRecord] says otherwise.
  LeanLedger(LeanProject project, {Directory? root, bool? usesProvedRecord})
      : _store = ResultStore('lean', root: root),
        _project = project,
        _usesProved = usesProvedRecord ?? root == null;

  /// Where the records are kept.
  Directory get directory => _store.directory;

  /// The directories of hand-written sources, as they are on disk.
  late final List<Directory> _libraries = [
    for (final library in _project.sources)
      Directory(library.resolveSymbolicLinksSync())
  ];

  static final _import = RegExp(
      r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)',
      multiLine: true);

  /// The modules that the Lean file [text] imports. A line that only looks
  /// like an import is counted too, which can only set a record aside.
  static Iterable<String> _imports(String text) =>
      _import.allMatches(text).map((match) => match.group(1)!);

  /// What decides how Lean is run in [directory], with [label] before the
  /// name of each file.
  static void _configuration(
      Directory directory, String label, StringBuffer contents) {
    for (final name in const [
      'lean-toolchain',
      'lakefile.toml',
      'lakefile.lean',
      'lake-manifest.json'
    ]) {
      final file = File('${directory.path}/$name');
      if (file.existsSync()) {
        contents
          ..writeln('$label/$name')
          ..writeln(file.readAsStringSync());
      }
    }
  }

  /// A line of Lean to begin the record of the check that is the Lean file
  /// [text], which differs whenever something the check depends on other
  /// than its text differs: the version of Lean, how the project is set
  /// up, or a hand-written file that [text] imports, directly or through
  /// another.
  String stampFor(String text) {
    final imports = _imports(text).toSet().toList()..sort();
    return _stamps[imports.join(' ')] ??= _stamp(imports);
  }

  String _stamp(List<String> imports) {
    // The hand-written files reached, by module name, and the libraries
    // they are in. A module found in no library is Lean's own or another
    // package's, which the toolchain and the manifest decide.
    final files = <String, File>{};
    final used = <int>{};
    final pending = [...imports];
    while (pending.isNotEmpty) {
      final module = pending.removeLast();
      if (files.containsKey(module)) {
        continue;
      }
      final path = module.replaceAll(RegExp('[«»]'), '').split('.').join('/');
      for (final (index, library) in _libraries.indexed) {
        final file = File('${library.path}/$path.lean');
        if (file.existsSync()) {
          files[module] = file;
          used.add(index);
          pending.addAll(_imports(file.readAsStringSync()));
          break;
        }
      }
    }

    final contents = StringBuffer();
    _configuration(_project.directory, 'project', contents);
    for (final index in used.toList()..sort()) {
      _configuration(_libraries[index], 'library $index', contents);
    }
    for (final module in files.keys.toList()..sort()) {
      contents
        ..writeln('module $module')
        ..writeln(files[module]!.readAsStringSync());
    }
    return '-- Checked with libraries and toolchain '
        '${sha256.convert(utf8.encode(contents.toString()))}.';
  }

  /// Whether the check that is the Lean file [text] is recorded: as having
  /// passed (`passed` is true), or as having been rejected in the way a
  /// test expected, with what Lean said. Null if there is no record of
  /// exactly [text].
  ({bool passed, String output})? lookup(String text) {
    final known = _store.lookup(text);
    final isolated = !_usesProved || ResultStore.rootOverride != null;
    if (known != null) {
      if (known.passed && !isolated) {
        _note(text);
      }
      return known;
    }
    if (isolated ||
        ResultStore.ignored ||
        !_proved.contains(provedHash(text))) {
      return null;
    }
    provedHits++;
    // Keep the full text so independent audits include package-record hits.
    _store.record(text);
    _note(text);
    return (passed: true, output: '');
  }

  /// Whether this stamped check still passes under this ledger's libraries
  /// and toolchain, rather than merely having a record under some stamp.
  bool hasCurrentPass(String text) =>
      text.startsWith('${stampFor(text)}\n') && (lookup(text)?.passed ?? false);

  /// Records that the check [text] passed, or with [rejection] that it was
  /// rejected as expected with that output.
  void record(String text, {String? rejection}) {
    _store.record(text, passed: rejection == null, output: rejection ?? '');
    if (rejection == null && _usesProved && ResultStore.rootOverride == null) {
      _note(text);
    }
  }

  /// Every recorded check made with the present libraries and toolchain:
  /// its text, and whether it is recorded as passed.
  List<({String text, bool passed})> get records => [
        for (final record in _store.records)
          if (record.text.startsWith('${stampFor(record.text)}\n'))
            (text: record.text, passed: record.result.passed)
      ];
}
