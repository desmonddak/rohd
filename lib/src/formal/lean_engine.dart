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

import 'package:rohd/src/formal/lean_project.dart';

/// Something Lean reported about text added to a [LeanSession]: the line it
/// concerns, counted from the start of that text, whether it is an error
/// rather than a warning, and the message.
typedef LeanDiagnostic = ({int line, bool isError, String message});

/// A 64-bit FNV-1a hash of [text] as 16 hexadecimal digits, computed in two
/// 32-bit halves so that it is the same on every platform.
String leanTextHash(String text) {
  int mul(int a, int b) =>
      ((a & 0xffff) * b + ((((a >>> 16) * b) & 0xffff) << 16)) & 0xffffffff;
  const prime = 0x01000193;
  var low = 0x811c9dc5;
  var high = 0x9747b28c;
  final units = text.codeUnits;
  for (var i = 0; i < units.length; i++) {
    final unit = units[i];
    low = mul(low ^ (unit & 0xff), prime);
    low = mul(low ^ (unit >>> 8), prime);
    high = mul(high ^ ((unit + i) & 0xff), prime);
    high = mul(high ^ ((unit >>> 8) ^ ((i >>> 8) & 0xff)), prime);
  }
  return high.toRadixString(16).padLeft(8, '0') +
      low.toRadixString(16).padLeft(8, '0');
}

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
      // A request from the worker to the server it takes this to be.
      _send({'id': id, 'result': null});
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
/// again by running Lean on it. The text begins with a line naming the
/// version of Lean and the contents of the hand-written libraries, so that
/// changing either sets every record aside.
class LeanLedger {
  /// Where the records are kept.
  final Directory directory;

  /// A line of Lean, beginning every record, that differs whenever the
  /// version of Lean or a hand-written file of the project differs.
  final String stamp;

  /// The record for the Lean [project], kept in [directory], by default
  /// [defaultDirectory].
  LeanLedger(LeanProject project, {Directory? directory})
      : directory = directory ?? defaultDirectory(project),
        stamp = _stamp(project.sources);

  /// Where records are kept unless a directory is given: `ROHD_LEAN_CACHE`,
  /// else `rohd/lean` under `XDG_CACHE_HOME`, else `~/.cache/rohd/lean`,
  /// and, where there is no home directory, inside [project].
  static Directory defaultDirectory(LeanProject project) {
    final environment = Platform.environment;
    final override = environment['ROHD_LEAN_CACHE'];
    if (override != null && override.isNotEmpty) {
      return Directory(override);
    }
    final cache = environment['XDG_CACHE_HOME'];
    if (cache != null && cache.isNotEmpty) {
      return Directory('$cache/rohd/lean');
    }
    final home = environment['HOME'] ?? environment['USERPROFILE'];
    return home != null && home.isNotEmpty
        ? Directory('$home/.cache/rohd/lean')
        : Directory('${project.directory.path}/.lake/rohd_proved');
  }

  static String _stamp(List<Directory> libraries) {
    // The hand-written files: not Lake's outputs, and not generated models.
    final contents = StringBuffer();
    for (final (index, library) in libraries.indexed) {
      final sources = <File>[];
      void collect(Directory directory) {
        for (final entry in directory.listSync()) {
          final name = entry.uri.pathSegments.lastWhere((s) => s.isNotEmpty);
          if (entry is Directory && name != '.lake' && name != 'Gen') {
            collect(entry);
          } else if (entry is File &&
              (name.endsWith('.lean') ||
                  name.endsWith('.toml') ||
                  name == 'lean-toolchain' ||
                  name == 'lake-manifest.json')) {
            sources.add(entry);
          }
        }
      }

      final root = Directory(library.resolveSymbolicLinksSync());
      collect(root);
      sources.sort((a, b) => a.path.compareTo(b.path));
      for (final file in sources) {
        contents
          ..writeln('$index${file.path.substring(root.path.length)}')
          ..writeln(file.readAsStringSync());
      }
    }
    return '-- Checked with libraries and toolchain '
        '${leanTextHash(contents.toString())}.';
  }

  File _file(String text, String kind) =>
      File('${directory.path}/${leanTextHash(text)}.$kind');

  /// Whether the check that is the Lean file [text] is recorded: as having
  /// passed (`passed` is true), or as having been rejected in the way a
  /// test expected, with what Lean said. Null if there is no record of
  /// exactly [text].
  ({bool passed, String output})? lookup(String text) {
    final record = _file(text, 'lean');
    if (!record.existsSync() || record.readAsStringSync() != text) {
      return null;
    }
    final rejection = _file(text, 'rejected');
    return rejection.existsSync()
        ? (passed: false, output: rejection.readAsStringSync())
        : (passed: true, output: '');
  }

  /// Records that the check [text] passed, or with [rejection] that it was
  /// rejected as expected with that output.
  void record(String text, {String? rejection}) {
    directory.createSync(recursive: true);
    void write(File file, String contents) {
      // Renaming is atomic, so tests running at once never read a part.
      File('${file.path}.$pid.tmp')
        ..writeAsStringSync(contents)
        ..renameSync(file.path);
    }

    final rejected = _file(text, 'rejected');
    if (rejection != null) {
      write(rejected, rejection);
    } else if (rejected.existsSync()) {
      rejected.deleteSync();
    }
    write(_file(text, 'lean'), text);
  }

  /// Every recorded check made with the present libraries and toolchain:
  /// its file, and whether it is recorded as passed.
  List<({File file, bool passed})> get records => !directory.existsSync()
      ? const []
      : [
          for (final file in directory.listSync().whereType<File>())
            if (file.path.endsWith('.lean') &&
                file.readAsStringSync().startsWith(stamp))
              (
                file: file,
                passed: !File('${file.path.substring(0, file.path.length - 4)}'
                        'rejected')
                    .existsSync(),
              )
        ];
}
