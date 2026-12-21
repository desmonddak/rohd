// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_project.dart
// Where Lean is run for a package, and where ROHD's Lean library is found.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:io';
import 'dart:isolate';

/// The Lake project in which Lean checks are made for a package, and the
/// hand-written Lean sources those checks may depend on.
///
/// ROHD's Lean library `Rohd` is shipped as sources inside the `rohd`
/// package, which may be installed read-only. Lake builds a library beside
/// its project file, so the library is never built where it is installed:
/// a package that depends on ROHD reaches it through a small Lake project
/// that [LeanProject.locate] writes under that package's `.dart_tool`,
/// naming the installed sources as its source directory.
class LeanProject {
  /// The Lake project directory in which Lean is run.
  final Directory directory;

  /// The directories of hand-written Lean sources a check may depend on:
  /// ROHD's library and, when the package has a Lean project of its own,
  /// that project.
  final List<Directory> sources;

  /// The root of the package whose checks are made in this project.
  final Directory package;

  LeanProject._(this.directory, this.sources, this.package);

  /// The record, kept with the package's sources, of the checks its tests
  /// make that Lean has passed: the SHA-256 of the text of each, one to a
  /// line. See `LeanLedger`.
  File get provedRecord => File('${package.path}/test/formal/lean_proved.txt');

  /// The Lake project holding ROHD's Lean library, as found in the `rohd`
  /// package that the running program resolves.
  static Directory get rohdLibrary {
    final library =
        Isolate.resolvePackageUriSync(Uri.parse('package:rohd/rohd.dart'));
    if (library == null) {
      throw StateError('The rohd package could not be located.');
    }
    return Directory.fromUri(library.resolve('../lean/')).absolute;
  }

  /// Where a package rooted at [package] reaches ROHD's Lean library: a
  /// Lake project named `rohd` that Lake may build into.
  static Directory dependencyOf(Directory package) =>
      Directory('${package.absolute.path}/.dart_tool/rohd_lean/rohd');

  /// The project for the package rooted at [package], by default the
  /// current directory, prepared for use.
  ///
  /// - In ROHD itself this is ROHD's own `lean` directory.
  /// - In a package with a `lean/lakefile.toml`, it is that directory. Its
  ///   Lake file is expected to require the package `rohd` at
  ///   `../.dart_tool/rohd_lean/rohd`, which is written here, as is its
  ///   `lean-toolchain`, so that ROHD decides the version of Lean.
  /// - In any other package it is the project written under `.dart_tool`,
  ///   which offers ROHD's library alone.
  factory LeanProject.locate({Directory? package}) {
    final root = (package ?? Directory.current).absolute;
    final rohd = rohdLibrary;
    final own = Directory('${root.path}/lean');
    final hasOwn = File('${own.path}/lakefile.toml').existsSync();
    if (hasOwn &&
        own.resolveSymbolicLinksSync() == rohd.resolveSymbolicLinksSync()) {
      return LeanProject._(own, [own], root);
    }
    final toolchain = File('${rohd.path}/lean-toolchain').readAsStringSync();
    final dependency = dependencyOf(root);
    _write(File('${dependency.path}/lean-toolchain'), toolchain);
    _write(File('${dependency.path}/lakefile.toml'), '''
# Written by ROHD. Do not edit.
name = "rohd"
defaultTargets = ["Rohd"]

[[lean_lib]]
name = "Rohd"
srcDir = "${rohd.resolveSymbolicLinksSync().replaceAll(r'\', '/')}"
''');
    if (!hasOwn) {
      return LeanProject._(dependency, [rohd], root);
    }
    _write(File('${own.path}/lean-toolchain'), toolchain);
    return LeanProject._(own, [rohd, own], root);
  }

  /// Makes [file] hold [contents], leaving it alone if it already does, and
  /// never leaving a part of it for another process or isolate to read.
  static void _write(File file, String contents) {
    if (file.existsSync() && file.readAsStringSync() == contents) {
      return;
    }
    file.parent.createSync(recursive: true);
    final temporary = file.parent.createTempSync('rohd_project_');
    final staged = File('${temporary.path}/contents');
    try {
      staged
        ..writeAsStringSync(contents)
        ..renameSync(file.path);
    } finally {
      if (staged.existsSync()) {
        staged.deleteSync();
      }
      temporary.deleteSync();
    }
  }
}
