# Parameter-space validation with Lean 4

ROHD's experimental Lean support distinguishes a component's **parameters**
(including input widths) from the **inputs and states** of one configuration.
Checking every input of a 4-bit gate proves that instance, not every width.

Import test support from `package:rohd/lean.dart`. The translator and model
types are available from `package:rohd/rohd.dart`.

## Local and CI validation

From the repository root, install the pinned toolchain and build the library:

```shell
bash tool/validation/install_lean.sh
```

The installer reuses an existing elan installation, honors `ELAN_HOME`, and
prints the PATH setting needed by subsequent interactive shells. It also
exports that path for subsequent GitHub Actions steps. Dart and Icarus Verilog
must already be installed for the formal tests.

The same runner is used locally and by the required formal workflow job:

```shell
bash tool/validation/run_lean.sh test --concurrency=2
bash tool/validation/run_lean.sh record --concurrency=2 --no-retry
bash tool/validation/run_lean.sh check --concurrency=2 --no-retry
ROHD_IGNORE_CACHE=1 bash tool/validation/run_lean.sh audit
```

`test` runs the formal suite; `record` refreshes all discovered proof records;
`check` verifies that the checked-in record is current without changing it.
Concurrent test isolates use separate collection files so no checked theorem is
lost from the merged manifest; freshness failures print the differing hashes.
All modes require Lean and build the library first. Record maintenance also
requests every supplied theorem rather than choosing cheaper enumeration.
Additional arguments are passed to `dart test`.

`audit` runs each current standalone ledger check in a fresh Lean process,
without consulting cached proof results. Package-record hits retain their full
source in the local ledger so they are audited too. Run `record` or `check`
before auditing, using the same `ROHD_CACHE` directory. This is distinct from
`#kernel_checked`: standalone replay also accepts valid solver-backed proofs,
whereas kernel auditing restricts the permitted axioms. The normal suite tests
cache reuse; the independent audit deliberately does not.

For downstream acceptance, run:

```shell
bash tool/validation/check_hcl.sh /path/to/rohd-hcl
```

This snapshots both repositories, including nonignored branch changes, with
private Git indexes and prints their content-addressed tree IDs. It checks a
publication dry run, builds ROHD and runs HCL's full formal suite from fresh
temporary directories. Only the temporary HCL copy receives a dependency
override to the exact ROHD snapshot; neither checkout's overrides, build
outputs nor package-resolution files are reused. Hosted dependencies must be
available in the Pub cache for HCL's offline resolution. Temporary sources are
removed on exit; this does not commit, publish or change either worktree.

## Proved regions and checked bindings

`ParameterSpace<C>` declares parameters and nonoverlapping `ParameterRegion`s.
A parameter can be covered in three ways:

| Coverage | Evidence |
| --- | --- |
| Symbolic | A theorem quantified over the parameter, such as `{w : Nat}` and operands of type `BitVec w` |
| Inductive | General theorems about a recursive model, with the generated structure bound to that model |
| Enumerated | Every value of a finite parameter domain covered separately |

A proved region supplies the general theorem names and a `binding` callback
returning `LeanChecks`. The callback must establish the stated properties of
the actual generated definition. Names and predicates are metadata, not
machine-checked proofs of coverage.

`certify(configuration)` checks that binding and returns its result, diagnostics
on rejection, or an explicit gap. An undeclared configuration or an overlap
is an error. Empty theorem lists and empty sets of binding checks are rejected.
Missing Lean follows `LeanChecks.build`'s normal skip policy;
`ROHD_REQUIRE_LEAN=1` makes it an error.

`structureOf(configuration)` returns the exact stamped binding text, including
the generated definitions and their library/toolchain dependencies. Identical
text reuses the same evidence in the Lean ledger. A changed constant, topology,
or width-dependent operation changes the text and needs a new check.

Enable symbolic inference with `LeanSynthesizer(genericWidths: true)`. It is
off by default. Signals transported or used in width-uniform operations may
remain symbolic, including XOR reduction and dynamic indexing with an independent
index width. With this inference-only option, slicing, concatenating, extending,
and replicating still force affected widths to be concrete. Use the explicit
parameterization below to retain dependent result-width expressions. A module
can have both symbolic and concrete widths.

An arbitrary Dart generator is **not** proved correct at every configuration by
checking a handful of instances. Each distinct generated structure still needs
a binding. Likewise, shape regions inferred by `Region.find` are discovery
results, not proof certificates. Their representatives, fitted laws, and edges
help find proof boundaries but do not establish behavior between sampled points.

## Gate pilot

[`lean_parameter_space_test.dart`](../test/formal/lean_parameter_space_test.dart)
applies this declaration to five regions:

| Region | Symbolic axes | Property |
| --- | --- | --- |
| Bitwise | Operand width | Each bit of NOT, AND, OR, and XOR has its Boolean meaning |
| Addition | Operand width | Sum modulo `2^w`, and the condition for carry |
| Signal shifts | Operand width and independent amount-bus width | Logical and arithmetic shift semantics |
| XOR reduction | Operand width | Parity of all operand bits |
| Dynamic indexing | Operand width and independent index-bus width | Selection of the indexed bit |

Bindings use the general lemmas in
[`Gates.lean`](../lean/Rohd/Spec/Gates.lean) and are audited with
`#kernel_checked`. Widths from 1 through 200, including both sides of 64 bits,
are built to check reuse; the theorems, not this selection of widths, establish
all-width behavior. An intentionally incorrect AND implementation is rejected.
Dependent-width wiring and zero-width signals remain explicit gaps in this
pilot's symbolic coverage.

The two-state indexing model returns zero outside the operand width, whereas
ROHD returns `X`. The indexing theorem describes that model; co-simulation
compares only defined outputs. It does not prove four-state equivalence for
out-of-range accesses.

This pilot adds coverage declarations; it does not replace the existing gate
proofs or ROHD/Lean/SystemVerilog co-simulation. Model correctness and agreement
with the simulator and generated RTL remain separate obligations.

### Dependent-width wiring bindings

[`lean_wiring_bindings_test.dart`](../test/formal/lean_wiring_bindings_test.dart)
binds actual generated slices, concatenations, and replications directly to the
general bit/value laws in `Gates.lean`. These are kernel-audited, search-free
proofs for every data value and bit index of each checked layout, not exhaustive
simulation or SAT search. The tests cover widths 1, 2, 63, 64, 65, 128, and 200,
replication counts 1, 2, and 3, and unequal concatenation operand widths.
Separate sampled ROHD/Lean/SystemVerilog checks exercise the generated models.

These tests deliberately use concrete layouts, each needing a fresh binding.
The general specification lemmas quantify over widths, slice bounds, and
replication count. The explicit mode below carries those parameters through
the generated definitions instead.

## Explicit dependent parameters and viable regions

`LeanSynthesizer(parameterization: ...)` accepts a `LeanParameterization` for
each annotated module. This is separate from annotation-free `genericWidths`.
The generator declares parameter provenance; synthesis propagates it and
checks that it describes the elaborated hardware. It does not guess whether
a concrete width of 16 means `W * N`, `W + V`, or a fixed 16.

`LeanWidthExpr` supports named natural-number parameters, constants, addition,
multiplication, truncated natural-number subtraction, division, remainder,
exponentiation, minimum/maximum, logarithms, rounding and predicate-selected
expressions. For example, a
generator retaining its actual `BusSubset` and `ReplicationOp` instances can
declare:

```dart
const w = LeanWidthExpr.parameter('W');
const v = LeanWidthExpr.parameter('V');
const n = LeanWidthExpr.parameter('N');
const l = LeanWidthExpr.parameter('L');
const k = LeanWidthExpr.parameter('K');

final parameters = LeanParameterization(
  values: {'W': width, 'V': otherWidth, 'N': copies, 'L': offset, 'K': length},
  widths: {input('a'): w, input('b'): v},
  slices: {window: const LeanSlice(start: l, length: k)},
  replications: {repeated: n},
);
```

`values` instantiate the built configuration but are **not substituted into
the symbolic Lean source**. A concatenation produces `BitVec (W + V)`;
replicating the selected slice produces `BitVec (K * N)`. Register state
retains these dependent types too. Constant padding can have a declared width
such as `T - W`, allowing dependent zero-extension without guessing its size.

Synthesis emits a `<definition>.Valid` predicate containing:

- The declared arithmetic constraints and compound `LeanParameterPredicate`s.
- Positive signal widths, replication counts, divisors and alignments.
- Positive slice lengths and bounds such as `L + K <= W`.
- Child validity constraints instantiated in the parent's parameter space.

An inconsistent seed configuration, incorrect operation annotation, unknown
parameter, or conflicting symbolic width is rejected. Equal concrete seed
widths do not justify identifying distinct parameters.

Each parameterized child needs a `children` mapping from its parameter names
to parent expressions. This mapping propagates port and state types and passes
explicit named arguments, including parameters that cannot be inferred from
input types. Unconditionally equal algebraic expressions can now use automatic
equality transports, described below. The translator never inserts truncating
casts or treats equal concrete seed widths as proof.

### Logarithmic and rounded parameters

| Expression | Meaning |
| --- | --- |
| `n ~/ d` | Floor division |
| `n % d` | Remainder modulo positive `d` |
| `n.pow(e)` | Natural-number exponentiation, including `0^0 = 1` |
| `n.ceilDiv(d)` | Ceiling division: `(n + d - 1) / d` |
| `n.roundUpTo(d)` | Least multiple of `d` at least `n` |
| `n.roundDownTo(d)` | Greatest multiple of `d` at most `n` |
| `n.log2Floor` | Floor base-two logarithm; zero maps to zero |
| `n.log2Ceil` | Ceiling base-two logarithm; zero and one map to zero |
| `n.bitLength` | Bits needed to represent `n`; zero maps to zero |
| `n.max(m)` | Larger of two parameter expressions |
| `n.min(m)` | Smaller of two parameter expressions |

Divisors and alignments must be positive. Dart evaluation rejects zero and
synthesis includes these requirements in `Valid`; Lean's total natural-number
division at zero must not be mistaken for a viable hardware configuration.
Use `capacity.log2Ceil.max(one)` for a nonzero index port, versus
`capacity.bitLength` for a count that must represent the full capacity.
They differ exactly at the power-of-two boundary.

[`Widths.lean`](../lean/Rohd/Spec/Widths.lean) proves, for positive capacity
`n` and positive divisor `d`:

- `ceilLog2 n <= k` exactly when `n <= 2^k`: minimal index capacity.
- `bitLength n <= k` exactly when `n < 2^k`: minimal full-count capacity.
- `log2 n = k` exactly when `2^k <= n < 2^(k+1)`: complete floor-log regions.
- `ceilDiv n d <= k` exactly when `n <= k*d`.
- `n <= roundUp n d < n+d`, with the result divisible by `d`.
- `roundDown n d <= n < roundDown n d+d`.

These are parameter-quantified, kernel-audited laws. Tests also bind generated
index/count/data ports to the logarithmic and rounded expressions, check
the exact viable region `0 < C`, `0 < W`, `0 < A`, check identical source
across boundary configurations, and cross-check Dart
evaluation against Lean at zero, powers of two and their neighbors, exact
multiples, remainders and non-power-of-two alignments.

### Arithmetic hyperspace regions

Constraints are composable symbolic predicates, not lists of sampled tuples.
Expressions provide `lt`, `le`, `eq`, `ne`, `divides` and `congruentTo`.
Existing `LeanWidthConstraint.less`, `.atMost` and `.equal` constructors remain
supported. Combine predicates using `&`, `|`, `~`, `implies` and `iff`; use
`predicate.choose(whenTrue, whenFalse)` for piecewise dependent widths.

For example:

```dart
const zero = LeanWidthExpr.constant(0);
const two = LeanWidthExpr.constant(2);
const w = LeanWidthExpr.parameter('W');
const a = LeanWidthExpr.parameter('A');
const k = LeanWidthExpr.parameter('K');
const e = LeanWidthExpr.parameter('E');

final aligned = a.divides(w);
final padded = zero.lt(w % a);
final capacity = k.le(two.pow(e));
final extent = (w % a).eq(zero).choose(w, w.roundUpTo(a));
final maskWidth = k.min(two.pow(e));
final region = zero.lt(w) & zero.lt(a) & zero.lt(k) &
    capacity & (aligned | padded);
```

Arithmetic requirements propagate from **every** predicate and expression
branch and through child parameter substitutions. Divisibility requires a
positive divisor, as do division and remainder. An unselected branch or true
disjunct cannot hide undefined arithmetic. This is deliberately conservative:
an expression with a zero divisor in any branch is not a supported generator
region, even though Lean's natural-number arithmetic is total.

[`Widths.lean`](../lean/Rohd/Spec/Widths.lean) also proves:

- Exact quotient cells: `n/d = q` iff `q*d <= n < (q+1)*d`.
- Exact residue cells: `n%d = r` iff some `q` satisfies `n = q*d+r` and `r<d`.
- Quotient/remainder decomposition and periodic congruence.
- Complete, disjoint aligned and positive-remainder regions.
- `roundUp n d = n` iff `d` divides `n`.
- Minimum/maximum branch regions, their sum identity, and positive-minimum viability.
- Positive truncated-subtraction regions and bounded subtraction cancellation.
- Positive-power regions, including the zero-exponent boundary.

The dependent-width tests bind a hierarchical generator to the four symbolic
parameters `W`, `A`, `K`, and `E`. Kernel-checked theorems establish its exact
legal domain `0<W`, `0<A`, `0<K`, `K<=2^E`, complete/disjoint aligned and padded
subregions, the piecewise extent's equality to rounded width, and the actual
gate behavior throughout that domain. Two concrete elaborations independently
check structural binding and simulator/RTL agreement; they do not prove the
regions. Child predicates are transported into differently named parent axes.

This language concerns natural-number generator parameters, not signed or
rational arithmetic. Nonlinear predicates can be stated symbolically; their
proofs still need appropriate Lean lemmas or induction. The translator does
not automatically solve arbitrary nonlinear arithmetic or discover a
generator's legal domain from Dart control flow.

### Automatic algebraic width transports

Explicit models recognize unconditional natural-number semiring identities:
associativity, commutativity, distributivity, constant coefficients, and
zero/one identities. For example, a parent's `A*C + B*C` input can feed a
child's `(A+B)*C` port; a receiver may spell the same width `B*C + A*C`.
Logarithms, division, remainder, powers, subtraction, minima/maxima and
predicate-selected widths are treated as opaque operations
for this normalization, with algebraically equal arguments recognized.

The Dart identity key is only a conservative discovery mechanism. Generated
Lean checks prove the equalities, and actual values cross the differing types
using `BitVec.cast` with a Lean equality proof. This cast preserves every bit
and the natural-number value; it is not `setWidth` and cannot truncate data.
Bindings continue through child input/output ports and register state.
Models without differing expressions retain their existing lowering.

Unconditional equality remains the default. For equalities requiring region
assumptions, set `LeanParameterization(widthEqualityProof: 'omega', ...)`.
This explicitly opts into **assumption-carrying models**: generated functions
take a proof of `<definition>.Valid` before their ordinary arguments. The
generator unfolds a copy of that proof into the local context and runs the
supplied Lean tactics for every width equality and `BitVec.cast`. `omega`
handles bounded subtraction; divisibility or nonlinear equalities can use
appropriate general Lean lemmas instead. The tactics must discharge actual
equality goals; their text is not trusted evidence.

For example, declaring padding `T-W` and the concatenation's output width
`T` now produces a cast justified by the inferred `0 < T-W`. A replication
with input width `A`, count `W/A`, and declared output width `W` or
`W.roundUpTo(A)` uses the declared premise `A.divides(W)` and checked
natural-number division lemmas. Omitting that
premise fails Lean checking even at an aligned seed such as `(W,A)=(24,8)`.

Parents automatically acquire validity arguments when their children need
them, prove child validity from their own generated region, and pass that
evidence through child calls, register transitions and event histories.
Output/state structure types remain independent of proof arguments.
`LeanModel` vector, trace and physical-transition guards prove concrete
validity before invoking these models. No invalid-region fallback or
truncating resize is introduced.

[`lean_dependent_width_test.dart`](../test/formal/lean_dependent_width_test.dart)
kernel-checks:

- Behavior quantified over all five parameters `W`, `V`, `N`, `L`, and `K`.
- Exact equivalence of the emitted valid region to `0 < W`, `0 < V`, `0 < N`, `0 < K`, and `L + K <= W`.
- Coverage and disjointness of the `N = 1` and `N > 1` subregions.
- Three-operand concatenation, symbolic slice bounds and replication, and zero-extension with an internal `T - W > 0` constraint.
- Child validity implication and synchronous/asynchronous register reset laws through differently named parent parameters.
- Minimal logarithmic index/count capacity and rounded bounds, binding these expressions to generated ports.
- Exact four-parameter arithmetic viability, residue coverage/disjointness, piecewise widths, and hierarchical predicate substitution.
- Automatic distributive and commutative width transports through child ports and asynchronous-reset register state, with sampled-only equality rejected.
- Assumption-carrying subtraction and divisibility casts, child validity propagation, event-driven capture/reset release, and rejected casts with missing premises.

Representative tuples, including boundary values and widths above 64 bits,
also check source-hash reuse and separate simulator/RTL agreement. The
quantified theorems establish behavior, not these sampled tuples.

`Valid` is a generated proposition, **not an automatic correctness
certificate**. A region binding must prove the intended behavioral theorem
under its assumptions. Claims of exhaustive region coverage need their own
Lean theorems, as the tests demonstrate. Arbitrary Dart control flow and
topology changes still require checked structural bindings. Explicit dependent
parameters support two-state and dual-rail four-state models.

### Reversed slices and fixed structured layouts

`LeanSlice(start: offset, length: count, reversed: true)` uses the **lowest
source index** for `start`, independent of direction. Output bit `i` selects
source bit `offset + (count - 1 - i)` when `i < count`. Synthesis checks the
declared direction against the actual primitive (either direction is equivalent
for a one-bit slice), requires positive length and in-bounds extent, and emits
symbolic extraction followed by `BitVec.reverse`, not a seed-sized unrolling.
`reverse_slice_bit` and `reverse_slice_involution` are general kernel-checked
laws. Tests prove the exact viable region and bind reversed slices through
parameterized child modules and register capture.

Fixed-topology `LogicStructure` ports can have independently symbolic field
widths. Declare widths on their scalar fields using `LeanParameterization.widths`;
packed widths and nested offsets are derived from the actual field order.
Child signatures preserve individual field expressions, not only total packed
widths. A swapped child substitution is rejected even when seed field widths
and total packed widths coincide.

The dependent-width tests bind a nested data/metadata structure with independent
`W` and `V` widths. They prove its exact `0 < W ∧ 0 < V` region, field-level
behavior through a child, and structured synchronous/asynchronous reset and
capture. Declare receiver-field widths explicitly when a packed procedural
assignment does not determine individual field widths. This fixed-topology
translation does not infer a new schema from a packed width or automatically
certify a variable-count generator. Parameter-dependent schema specifications
and additional typed primitive bindings are described below.

### Parameter-dependent typed schemas and array dimensions

[`Layouts.lean`](../lean/Rohd/Spec/Layouts.lean) defines `PackedLayout` with
bit fields, heterogeneous low/high pairs, and repeated element schemas.
`PackedLayout.Value` preserves the field types: a repeated schema with count
`N` has values `Fin N → element.Value`, not a seed-sized list. Nested arrays
have independently symbolic dimensions, and element widths and counts may be
expressions over the same interacting parameters. For example, a matrix of
data/tag pairs has type
`Fin R → Fin C → (BitVec W × BitVec V)` and total width `R * (C * (V + W))`.
No parameter sweep or common-width field coercion is involved.

Kernel-checked layout laws establish:

- `decode_encode` and `encode_decode`: exact round trips in both directions for every recursive schema, count, field value, and packed bit vector. Together with `encode_injective`, these exclude lost bits, aliased fields, and unrepresented packed bits.
- `field_extent`, `unpackFields_at`, and `matrix_at`: bounded indices select exactly their symbolic packed offsets. Matrix element `(r, c)` starts at `r * (C * elementWidth) + c * elementWidth`; bounded nested slices compose without truncation.
- `mux_refines`: packed mux selection agrees with selection of the entire typed value.
- `register_refines` and `register_run_refines`: packed enable/reset transitions refine typed register transitions for arbitrary input runs and arbitrary typed reset values, including nonuniform fields.
- `array_zero`: zero reset clears every typed array element.

Element zero occupies the least-significant bits, matching ROHD structure
element order. The abstract codec also handles empty arrays and zero-width
fields; this does not relax ROHD/SystemVerilog hardware representability
restrictions or certify unsupported empty hardware ports.

[`lean_layouts_test.dart`](../test/formal/lean_layouts_test.dart) binds actual
`TypedLogicArray` matrices of two-field structures, generic typed `mux`, and
typed `FlipFlop` with enable and synchronous zero reset. Each generated
topology has an exact `0 < W ∧ 0 < V` region theorem, all-value typed selection,
whole-state step and arbitrary-run refinements, and field-level capture,
hold, offset, and reset equations. Parent/child field-width substitutions are
explicit. The array counts are arbitrary in the schema proofs; hardware
bindings specialize those counts to each elaborated topology rather than
mistaking one concrete array for a proof of the Dart elaborator.

ROHD/Lean/RTL replay covers singleton, two-entry, and two-dimensional four-entry
layouts, one-bit and above-64-bit fields, distinct per-field patterns, changing
inputs while disabled, selection, reset priority over disabled enable, and
nested parent composition. A false data/tag offset binding is rejected even
when the seed fields have equal widths.

#### Symbolic dimensions in generated array hardware

`LeanParameterization.arrayDimensions` opts a `TypedLogicArray` (including
`LogicArray`) into symbolic whole-array lowering. For example,
`arrayDimensions: {matrix: [r, c]}` describes the array's actual dimensions
using `LeanWidthExpr` expressions, while `widths` still declares each scalar
field's symbolic width. Annotate array ports at each parameterized boundary
and pass the dimensions through `children`, just like field widths.

Synthesis checks rank, each elaborated dimension, and the ordered symbolic
field layout of every element. Element widths must agree symbolically, not
merely at seed values. Complete structural wires are recognized only when
every leaf connects to the corresponding source leaf at the same array
boundary; partial copies and permutations are not silently generalized.
Whole-array muxes remain packed selections, and annotated typed `FlipFlop`s
use one packed state value rather than one seed-sized state field per leaf.
Unannotated fixed-layout lowering remains unchanged.

The matrix tests now bind actual root/nested mux-and-register hardware with
independent **`R`, `C`, `W`, `V`**, not just independently symbolic field widths
at a fixed element count. The exact viable region is
`0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V`. Kernel-checked selection, whole typed-state
step/arbitrary-run refinement, and indexed field-offset laws quantify over
all matrix entries. Four-state event bindings additionally preserve the
complete clock history and arbitrary dual-rail payloads over those same
symbolic dimensions. These bound families use enable and synchronous zero
reset; fixed-layout reset bindings elsewhere cover further reset forms.

Independent ROHD/Lean/RTL replay covers singleton and non-square matrices,
including `(R,C,W,V) = (2,3,8,3), (3,2,65,7)`, root/nested two-state
composition, and raw four-state capture, stalls, clock poisoning and reset
recovery. X/Z rails and distinct initial states are retained. The four-state
replay uses known mux selects; retained ROHD/SystemVerilog unknown-select
differences are not normalized. Incorrect rank/dimensions, seed-equal child
dimension swaps, nonuniform symbolic fields, unused declarations, and
seed-sized element reads/permutations are rejected explicitly. A false
row-stride substitution is separately rejected by Lean.

#### Bounded generator-time array selections

`LeanParameterization.arrayIndices` opts individual element reads into
symbolic lowering. For example, `arrayIndices: {selectedEntry: [i, j]}`
associates generator-time coordinates with the actual element selected from
`matrix.arrayElements`. The key is the configured array element, not one of
its scalar fields. Its array must have symbolic `arrayDimensions`.

Synthesis checks the index rank and each elaborated coordinate, derives
row-major strides from symbolic dimensions and element widths, and adds a
strict bound for every axis to `Valid`. It never uses the seed's row stride
as a symbolic stride. Fields inside the selected element retain their own
symbolic offsets. Unused annotations are rejected, and unannotated element
reads and seed-sized permutations still fail explicitly.

Root/input-bundle/child-output read bindings quantify independently over
`R,C,W,V,I,J`. Their exact region is
`0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V ∧ I < R ∧ J < C`.
Kernel-checked theorems identify the generated outputs with the bounded
typed matrix decode and prove that the entire selected element fits within
the packed input. Four-state projection theorems preserve both rails without
requiring known payloads. Independent ROHD/Lean/RTL replay covers singleton
and non-square arrays, wide fields and all raw X/Z states. Boundary checks
exclude the first out-of-range row and column; Lean independently rejects a
false stride claim about an actual generated output even from a square seed.

These are bindings for supported whole-array primitives and **explicit
generator-time selections**, not a proof of arbitrary Dart loops or every
array generator.

#### Runtime array selection

`ArrayIndex<T>(array, index).selected` selects a configured element of a
`TypedLogicArray` (including `LogicArray`) while preserving its hardware type.
Multidimensional arrays use a **flattened** unsigned index in `arrayElements`
order, not a separate index bus for each axis. Internally it uses the existing
`cases<T>` implementation with an all-X default. Valid selections preserve
the selected payload's X/Z bits; unknown or out-of-range addresses return all
X. Empty arrays, zero-width elements and index buses too narrow to address
every element are construction errors. Existing `selectIndex`/`selectFrom`
behavior and defaults are unchanged.

Lean lowering treats this closed primitive as a packed symbolic selection,
not an unrolled list of seed-sized cases. Annotate its array with
`arrayDimensions` and scalar field widths as above; declare the index width
independently in `widths`. For a matrix of two-field entries, checked root
and nested bindings quantify over independent `R,C,W,V,K`, with exact region
`0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V ∧ 0 < K ∧ R*C ≤ 2^K`.
The capacity bound is inclusive: a two-bit index can address four elements.

[`ArrayIndex.lean`](../lean/Rohd/Spec/ArrayIndex.lean) proves bounded typed
decode refinement, element extent, dual-rail selection and the unknown and
out-of-range exceptional regions for arbitrary counts, element schemas and
index widths. Hardware bindings identify the generated selector with these
specifications. Two-state lowering requires explicit
`invalidConstantsAsZero: true`; its zero outside the array is an abstraction,
not a backend-equivalence claim about invalid addresses. Known in-range
two-state/four-state selections agree.

Independent raw ROHD/Lean/RTL replay covers singleton, power-of-two and
non-square arrays, wide fields and independently wide index buses, every
representable small address, unknown indices, and X/Z payloads. Lean rejects
a false claim that an actual out-of-range hardware result is known zero.
This supplements the quantified primitive binding; it does not prove the
Dart elaborator or arbitrary list-selection generators universally correct.

#### Per-axis runtime matrix selection

`ArrayIndex<T>.matrix(array, row, column)` accepts a rank-two array and
independently sized unsigned axis buses. Each axis is checked separately;
an unknown or out-of-range coordinate produces all X even if its flattened
offset would point into another legal row. Construction rejects rank
mismatches, empty/zero-width elements and insufficient capacity on either
axis. The implementation uses nested existing `cases<T>` blocks, not a
finite-width multiplication/addition whose intermediate result could wrap.
The flattened constructor and existing selection APIs are unchanged.

Root/nested hardware bindings quantify over independent `R,C,W,V,KR,KC`.
Their exact region is
`0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V ∧ 0 < KR ∧ 0 < KC ∧ R ≤ 2^KR ∧ C ≤ 2^KC`.
The Lean specification uses unbounded natural-number offsets and
kernel-checked typed matrix decode refinement, bounded element extent,
four-state selected/exceptional regions, and known in-range agreement
between two-state and four-state values. Flattening to `(row*C+column)*width`
is proved only under both axis bounds. As for the flattened constructor,
two-state lowering requires explicit `invalidConstantsAsZero: true`.

Independent ROHD/Lean/RTL replay covers every small representable coordinate
pair, singleton/power-of-two/non-square shapes, 65-bit fields, independently
65/66-bit axis buses, raw X/Z payloads and unknown coordinates. A false claim
that column `C` selects row 1, column 0 is rejected about actual generated
hardware. This is a checked binding for this rank-two primitive family, not
a proof of arbitrary Dart loops or every multidimensional generator.

#### Arbitrary-rank per-axis selection

`ArrayIndex<T>.axes(array, indices)` extends separate-axis selection to any
positive rank, using one unsigned bus per dimension in declaration order.
Construction rejects missing/extra indices, empty arrays, zero-width elements
and buses too narrow for their own dimensions. Nested cases check each bound
independently, without finite-width offset arithmetic or cross-axis aliasing.
The flat and matrix constructors retain their existing APIs and semantics.

The `ArrayAxes` specification in
[`ArrayIndex.lean`](../lean/Rohd/Spec/ArrayIndex.lean) quantifies over an
arbitrary list of axes. It proves that bounded row-major coordinates produce
an offset below the product of dimension sizes and an element slice within
the packed extent. `axesIndex_typed` connects selection to the flattened
typed-array codec for an arbitrary element schema. `axesIndexFour` preserves
the selected raw rails, and its exceptional region is exactly the presence
of an unknown or out-of-range axis. Rank-two compatibility theorems identify
these functions with the existing matrix specification.

Each elaborated selector rank has symbolic bindings over independent axis
sizes `Dᵢ`, index widths `Kᵢ` and element field widths. For the two-field
fixtures, the exact region is `W,V > 0` and, for every axis,
`Dᵢ > 0 ∧ Kᵢ > 0 ∧ Dᵢ ≤ 2^Kᵢ`. Four-state lowering retains all-X exceptional
results; two-state lowering still requires the explicit
`invalidConstantsAsZero` abstraction.

[`lean_array_axes_test.dart`](../test/formal/lean_array_axes_test.dart)
kernel-checks root/nested bindings, legal/exceptional selection and extent
for ranks one through four, with every stated size and width quantified.
Independent raw ROHD/SystemVerilog/Lean replay covers singleton axes,
non-square shapes, 65-bit fields, independent 65/66-bit address buses,
high-bit overflow and X/Z coordinates/payloads. Lean rejects a false
hardware-equivalence claim that an overflowing middle axis aliases a legal
outer-axis coordinate. The specification is rank-independent; a particular
generated binding has its elaborated rank. This is primitive lowering with
independent hardware replay, not a proof of arbitrary Dart generators or
the translator itself.

#### Uniform per-element maps

`ArrayMap<T>(array, elementBuilder).mapped` composes a module at every
configured array element while preserving the original type, dimensions
and field layout. Kernels must have exactly one input and one output;
the input must connect directly to the supplied element. Construction
checks the actual port/leaf identities and the output layout instead of
accepting a callback result wired to an unrelated external source.

Symbolic Lean lowering supports **stateless kernel hierarchies**, with
identical generated Lean dependency closures and identical symbolic child
arguments at every position. Annotate both array
ports with `arrayDimensions`, declare scalar field widths, and provide
`children` arguments for each module in `elementModules`. Declare the
kernel's own field-width parameterization and each nested module boundary
too. `plainLocals: true` avoids
rejecting equivalent kernels solely because their intermediate names differ.
Source comparison is conservative: unlike a semantic equivalence proof,
it may reject differently written but equivalent kernels.

Lowering emits a single count-parametric packed map over the checked kernel,
not a seed-sized list of transformed leaves. For uniformity checking,
reachable child definitions are recursively compared by complete generated
source, using interned source identities in place of module names. Identical
outer wrappers therefore cannot conceal different descendant operations.
Symbolic child substitutions and validity evidence remain part of the checked
source. This comparison does not rely on definition names or a hash collision.
State anywhere in the kernel hierarchy, position-dependent operations and
inconsistent child parameter substitutions, including seed-equal field-width
swaps, are rejected.
Both rails are mapped together through the kernel; it would be incorrect
to apply the two-state function independently to the invalidity rail.

[`ArrayMap.lean`](../lean/Rohd/Spec/ArrayMap.lean) proves arbitrary-count
element-selection laws and typed decode refinement, with a corresponding
dual-rail element law for arbitrary four-state kernels.
[`lean_array_map_test.dart`](../test/formal/lean_array_map_test.dart) binds
root/nested hardware that inverts each entry's data field while transporting
its tag, both as leaf kernels and through multiple nested kernel modules.
Exact-region and element-refinement proofs quantify over independent
`R,C,W,V`; the region is `0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V`.
Raw ROHD/Lean/RTL replay covers singleton and non-square shapes and wide
fields through both kernel forms. Z becomes X in the inverted field, while
transported tag Z survives. Tests reject different leaf operations hidden by
identically named wrappers, deep registers and nested symbolic argument swaps.
Lean independently rejects a false identity claim about the generated map.

This certifies the supported uniform mapped-kernel family, not arbitrary
Dart callbacks at all possible configurations. Every elaborated kernel is
checked for uniformity; a callback choosing a different kernel at another
configuration must be checked again. Heterogeneous/stateful maps and arbitrary
variable heterogeneous field-type generators remain open. Checked general
index-expression permutations, nested array counts and independently clocked
register-bank counts are supported separately below.

#### Checked structural matrix transposes

The existing `TypedLogicArray.transpose()` already constructs live hardware
wires. `LeanParameterization.arrayTransposes` binds a rank-two instance to
a symbolic transpose instead of unrolling its seed shape:

```dart
arrayDimensions: {source: [r, c], target: [c, r]},
arrayTransposes: {target: source},
```

The map goes **from target to source**. Annotate scalar field widths as for
other typed-array families. Both arrays need symbolic dimensions, and the
target's expressions must be the source's expressions in swapped order;
equal square-seed dimensions do not justify substituting `R` for `C`.
Synthesis checks every ordered scalar leaf of every target element against
the corresponding transposed source element, following only wire aliases.
Missing fields, arithmetic transformations and incorrect permutations fail
explicitly. Unused transpose annotations are also rejected. Existing runtime
transpose behavior and the rejection of other unannotated symbolic rewiring
are unchanged.

[`ArrayTranspose.lean`](../lean/Rohd/Spec/ArrayTranspose.lean) proves bounded
element placement, typed matrix decode refinement and transpose-twice identity
for arbitrary dimensions and element widths. The dual-rail version transports
both rails unchanged and proves involution for arbitrary X/Z payloads, with no
known-value premise.
[`lean_array_transpose_test.dart`](../test/formal/lean_array_transpose_test.dart)
binds actual root/nested transpose and round-trip hardware over independent
`R,C,W,V`, with exact region `0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V`.
Independent ROHD/Lean/RTL replay covers singleton, one-row and non-square
matrices, 65-bit fields, distinct known elements and raw X/Z rails.

Square-seed identity wiring, unswapped symbolic dimensions, invalid ranks and
unused claims are rejected by the structural/API checks. Lean independently
rejects a false transpose-as-identity claim about generated non-square
hardware. This is a checked rank-two transpose family. Other permutations
require the checked schemas below, not an unchecked Dart generator.

#### Checked general permutations and nested heterogeneous payloads

`LeanParameterization.arrayPermutations` maps each destination array to a
`LeanArrayPermutation` containing its source, destination-to-source index
expression, inverse expression and Lean inverse-law tactics. Both expressions
use the reserved natural variable `index` and the module's declared parameters.
For example, reversal uses `N - 1 - index` in both directions, with
`proof: 'exact Rohd.Spec.ArrayPermutation.reverse_laws N'`.
These annotations describe existing wires; they do not generate or repair them.

Source/destination cardinalities must agree symbolically, not just at the
seed. Every configured element's complete ordered leaf wiring is checked.
Lean then checks both bounds and both inverse laws for **every** bounded index
in the declared parameter region. Index expressions must be total: expressions
carrying partial-operation requirements are rejected. Unused declarations,
duplicate sources, conflicting transpose annotations and the reserved module
parameter name `index` are rejected. A schema that matches the three-element
seed but becomes non-bijective at other counts fails its Lean obligation.

[`ArrayPermutation.lean`](../lean/Rohd/Spec/ArrayPermutation.lean) proves
element placement, inverse round trips and typed decode refinement for
arbitrary counts, widths and bounded bijections. Its four-state permutation
transports both rails independently without normalization and preserves all X.
Reversal and one-position cyclic rotation have kernel-checked count-independent
inverse/bounds laws; callers can supply proofs for other total index expressions.

Dimension provenance now propagates recursively through nested typed-array
boundaries before deriving their packed widths. A packet with a tag of width
`V` and `K` data/valid samples of widths `W`/1 therefore has width
`K * (1 + W) + V`, not a seed-sized sum. The bound outer array has `N` such
packets. Annotate each nested array boundary with its own dimension expressions
and each varying scalar field width; no relationship is guessed from equal
configured sizes.

[`lean_array_permutation_test.dart`](../test/formal/lean_array_permutation_test.dart)
binds actual root/nested reversal, rotation and inverse hardware for independent
`N,K,W,V`, proves the exact region `0 < N ∧ 0 < K ∧ 0 < W ∧ 0 < V`, and checks
the nested typed decode. Independent raw ROHD/Lean/Icarus replay covers
singleton, odd and power-of-two outer counts, varying inner counts and
1/8/65-bit data with heterogeneous tag/valid fields and X/Z payloads.
This certifies the declared nested schema family, not arbitrary future changes
to the number or types of heterogeneous fields.

#### Count-parametric independent clock/reset banks

`LeanParameterization.arrayRegisterBanks` binds an existing output array to
`LeanArrayRegisterBank(data: ..., clocks: ..., enables: ..., resets: ...,
resetValues: ...)`. Each destination element must be driven by its own direct
child `FlipFlop`, with its matching data, clock, enable, reset and reset-value
element. Clocks and resets must be direct input arrays of the annotated module.
The checker verifies every configured connection, asynchronous mode
and optional immediate reset inversion. Payloads may use the nested schemas
above. Control arrays contain one bit per payload element and must have the
same **symbolic** cardinality. A shared clock accidentally wired to every
element is rejected, even at a seed where all clock values are identical.

This lowering requires `fourState: true, eventDriven: true`. It emits packed
payload and previous-clock/reset vectors parameterized by `N`, not a
seed-sized list of state fields. `asyncReset` and `activeLow` are uniform
within a bank; each element nevertheless has its own independent trigger,
reset and enable. It does not interpret a broadcast list of triggers as
independently clocked stages.

[`ArrayEventBank.lean`](../lean/Rohd/Spec/ArrayEventBank.lean) proves that each
bounded element follows the scalar synchronous/asynchronous RTL event
specification and lifts this through arbitrary finite settled event histories.
Root/nested hardware bindings quantify over both counts and field widths,
all state/input rails and arbitrary event lists; initial-state and Moore-output
bindings are checked separately. Independent raw replay covers varying clock
counts, single-domain captures, held reset-value changes, invalid and held
triggers, invalid enables, reset recovery and heterogeneous X/Z payloads.
Generated Lean is compared to raw RTL; raw ROHD is checked separately against
the existing per-element ROHD event interpretation. Initial ROHD Z versus
RTL/Lean X and invalid-trigger/control disagreements are preserved explicitly.

Wrong clock-domain wiring, reset modes, reset values, seed-equal symbolic
cardinalities, sampled mode and two-state mode are rejected. This is not a
physical CDC/metastability or reset-release proof, does not support general
derived clocks/reset expressions, and does not certify arbitrary stateful
element kernels or heterogeneous per-element reset modes.

#### Compositional array algebra

[`ArrayMap.lean`](../lean/Rohd/Spec/ArrayMap.lean) proves fusion for arbitrary
element functions `f` and `g` and arbitrary counts:

```text
map g (map f array) = map (fun element => g (f element)) array
```

[`ArrayAlgebra.lean`](../lean/Rohd/Spec/ArrayAlgebra.lean) transports flat maps
to nested matrix widths with explicit associativity casts, proves their
fusion and bounded element laws, and proves that a uniform element map
commutes with transpose for arbitrary dimensions and widths. Four-state
fusion and commutation quantify over arbitrary `LV` element functions,
including functions that mix the value and invalidity rails; they do not
assume known inputs or independently map each rail.

[`lean_array_algebra_test.dart`](../test/formal/lean_array_algebra_test.dart)
binds actual serial maps, a fused hierarchical kernel, and both
map/transpose orderings to these specifications. Root and nested
two-state/four-state proofs quantify over independent `R,C,W,V`, with exact
legal region `0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V`. The representative kernels
invert the data field and transport the tag. Independent ROHD/Lean/RTL
replay covers singleton/non-square matrices, 65-bit fields and raw X/Z.
Lean rejects a false identity theorem about the fused hardware: two NOTs
convert Z data to X, while transported tag Z survives.

Fusion and reordering therefore preserve four-state behavior, but do not
justify replacing a double-NOT kernel with identity. These are
kernel-checked algebraic laws and checked supported-family hardware bindings,
not an automatic hardware optimizer or a proof of arbitrary Dart generators.

#### Runtime selection through transformations

[`ArrayAlgebra.lean`](../lean/Rohd/Spec/ArrayAlgebra.lean) also proves how
rank-two runtime selection composes with maps and transposes. For arbitrary
element functions and known, independently bounded row/column coordinates,
selecting from a mapped matrix equals mapping the selected element.
The exact four-state interchange region is:

```text
(known row ∧ known column ∧ row < R ∧ column < C) ∨ f(allX) = allX
```

An unknown or out-of-range coordinate selects all X regardless of the mapped
payload. Moving the kernel after selection is therefore valid in that region
only if it preserves all X. In the explicitly opted-in two-state
`invalidConstantsAsZero` abstraction, the corresponding invalid-address
condition is `f(0) = 0`, not all-X preservation. Four-state NOT preserves X,
but two-state NOT does not preserve zero, so these conditions cannot be
interchanged.

Selecting `[column,row]` from a transpose equals selecting `[row,column]`
from the original matrix without a legal-address premise: both routes
preserve the same selected payload rails or return their same exceptional
result. The theorem quantifies over independent axis bus widths, dimensions
and element width, with no finite-width flattening arithmetic.

[`lean_array_algebra_test.dart`](../test/formal/lean_array_algebra_test.dart)
binds actual map/select, select/map and transpose/select routes in root and
nested hardware. These proofs quantify over independent `R,C,W,V,KR,KC`;
the exact legal configuration region requires each parameter positive and
`R ≤ 2^KR ∧ C ≤ 2^KC`. Both a data-inverting/tag-transporting kernel and a
constant-one-data/tag-transporting kernel are checked. The former additionally
has an unconditional four-state interchange proof, including unknown
coordinates. The latter supplies rejected unguarded interchange claims in
both semantic models.

Independent raw ROHD/Lean/RTL replay covers every legal element in the tested
singleton/non-square shapes, each out-of-range axis, X/Z coordinates and
payloads, 65-bit fields and independent 65/66-bit axis buses. Child array
signatures are resolved before deriving consumer layouts, so chaining a
symbolic map output into a runtime selector does not freeze its dimensions
to the elaboration seed. This remains a checked supported-family binding,
not universal certification of arbitrary Dart generators or automatic
selection/map rewrites.

#### Transport across register event histories

[`ArrayRegister.lean`](../lean/Rohd/Spec/ArrayRegister.lean) connects payload
transformations to resettable registers. Its sampled two-state law transports
an arbitrary function through an enabled register step provided the same
function is applied to the old state, data and reset value.
Its four-state event law and arbitrary-run theorem cover both RTL and ROHD
semantics separately, synchronous/asynchronous reset and either clock
polarity. They retain clock/reset histories unchanged. The unrestricted law
covering both semantics requires the payload function to preserve all X,
so ROHD control/trigger poison remains poison; the RTL-specific law needs
no such premise once the initial states correspond.
These theorems do not assert that RTL and ROHD agree on invalid triggers.

The transpose specialization proves all-X preservation for arbitrary matrix
dimensions and element width. Thus transpose-before-register and
register-before-transpose commute over arbitrary finite settled event
histories, including invalid controls/triggers, when their initial states
and trigger histories correspond and **reset payloads are transposed too**.
Reset-value changes without a triggering event do not recapture storage.
This is not a combinational reset-level mask or a delta-cycle race model.

Element-map transport lifts an arbitrary kernel's all-X preservation to
arbitrary packed counts and matrix dimensions, including symbolic element
widths. For positive counts this condition is equivalent to all-X preservation
of the packed map; an empty map cannot establish a property of its kernel.
`matrixMap_next` and `matrixMap_run` specialize register transport to these
maps. Data **and reset payloads** must pass through the same map.

`recover_eq` normalizes clock/reset histories, asserts reset at a held clock
and samples it at the active edge, recovering the chosen reset payload from
arbitrary initial storage and histories. `run_after_recovery` then establishes
map correspondence for every subsequent finite event history under the
all-X-preservation premise. These laws cover both event semantics, both reset
modes and either edge polarity.

[`lean_array_register_test.dart`](../test/formal/lean_array_register_test.dart)
binds actual root/nested rising-edge typed-array flop compositions to the
RTL event specification over independent `R,C,W,V`, for both transpose and
element-map orderings. It proves the exact
configuration region `0 < R ∧ 0 < C ∧ 0 < W ∧ 0 < V`, the corresponding
initial-state invariant, preservation at every event and output equivalence
after an arbitrary input-event list. Hardware bindings cover dynamic
synchronous/asynchronous reset values and active-high/low reset signals.
The generic specification also supports falling edges; these particular
hardware fixtures use rising-edge `FlipFlop` instances.

Independent raw replay covers singleton/non-square matrices, 65-bit fields,
X/Z payloads, unknown enables, partial clock edges, unknown resets,
held-reset payload changes and recovery. Generated Lean traces are checked
against RTL; ROHD traces are checked against the separate ROHD event
specification. RTL/Lean storage starts all X, whereas raw ROHD storage starts
all Z. The inversion kernel preserves all X but not all Z: the mapped
orderings intentionally disagree before reset aligns their stored payloads.
Replay explicitly checks that initial difference and asserts ROHD equivalence
only after reset alignment; transpose preserves both initial encodings.
No X/Z normalization conceals the retained cross-backend differences.
Lean rejects false hardware-equivalence theorems that transform data but
leave a nonuniform reset value untransformed.

A separate constant-data kernel does not preserve all X. Lean rejects its
claimed RTL initial-state equivalence; raw replay also shows that a later
invalid trigger breaks its reset-aligned ROHD equivalence. RTL's partial-edge
capture instead retains agreement in that example. Thus reset alignment
alone does not remove the all-X-preservation requirement for arbitrary later
ROHD event histories. These are transport laws and bindings, not an automatic
register-retiming optimizer or certification of arbitrary Dart generators.

#### Exact event-sensitive transport regions

`rtl_next_map` and `rtl_run_map` transport **any** payload function through
RTL register events from corresponding states, with transformed data and
reset values. RTL conditionals select existing payloads rather than inject
poison, even for unknown controls and partial clock edges. This does not
establish correspondence of independently initialized all-X registers for a
kernel that changes all X.

`next_map_iff` proves the exact one-event region: transport holds iff the
semantics is RTL, the ROHD event does **not** execute poison, or the payload
function preserves all X. `poisons` accounts for held triggers, active versus
inactive edges, both asynchronous trigger histories and the reached reset/
enable branches. Thus an unchanged invalid trigger can be safe when no
trigger changes; an inactive known clock edge can ignore an unknown enable;
an asserted known reset masks an unknown enable. Unknown payload bits,
including an all-X payload, are not themselves an executed poison event.

`SafeHistory` tracks this event-dependent region through arbitrary finite
ROHD histories. `run_map_safe` needs no all-X-preservation premise inside
that region. `rtl_run_after_recovery` and `run_safe_after_recovery` establish
the corresponding arbitrary suffix results after reset from unrelated
initial states. The one-step iff assumes related old states; a safe event
need not repair an earlier mismatch, and a later reset can repair one.
Consequently, a poison-free history is sufficient, not necessary, for
equality only at the end of a history.

Checked root/nested constant-data-map hardware bindings prove actual RTL
step/run preservation from related states and a three-event reset prefix
that establishes correspondence from arbitrary hardware states, over
independent `R,C,W,V` and both reset modes/polarities. Independent raw replay
checks each ROHD poison classification and both register trajectories against
Lean, and RTL traces against the generated model. It covers singleton and
non-square matrices, 65-bit fields, ignored invalid controls, held invalid
triggers, asynchronous cross-trigger poison, invalid payload capture and
reset repair. The constant data is numeric `1`, not an inferred symbolic
all-ones family.

## Sequential parameter regions

[`Sequential.lean`](../lean/Rohd/Spec/Sequential.lean) supplies width-independent
register and counter transition/run specifications.
[`lean_register_regions_test.dart`](../test/formal/lean_register_regions_test.dart)
binds eight scalar register configurations:

- Enable absent or present.
- No reset, synchronous constant reset, synchronous signal-valued reset, or asynchronous constant reset.

Each configuration has kernel-audited next-state, observed-output, and
arbitrary-input-list refinement theorems, with symbolic payload width.
The asynchronous output law also captures reset taking effect between edges.
Widths 1, 2, 8, 65, and 200 produce identical stamped binding text; width 8
additionally runs ROHD/Lean/SystemVerilog co-simulation.

These are arbitrary-run proofs, not bounded unrolling. They do not establish
all structured register layouts, arbitrary reset constants, asynchronous
signal-valued reset, or multiclock semantics.

### Inductive pipeline depth and arbitrary runs

The same specification library defines `pipelineShift`, `pipelineNext` and
`pipelineRun` for lists of arbitrary length, and proves depth preservation,
reset-to-zero and hold laws. `pipelineShift_eq_take` exposes the old-state
shift as a single list operation for downstream bindings. `pipelineSignal`
and `pipelineAdvance` specialize the computation-stage models to identity
functions, so `pipeline_latency`, `pipelineAdvance_output` and
`pipelineAdvance_latency` reuse the arbitrary-depth proofs below.

The register-region tests bind actual ROHD `Pipeline` implementations with
one and three identity stages to this specification. Each binding proves:

- The complete next-state equation, including common stall/enable and synchronous reset.
- State refinement for every input list using the general `runState_refines` theorem.
- Output latency for every input stream and every time after the latency, not merely a bounded unrolling.

The specification's depth theorem is unbounded; the Dart elaborator itself
is not verified. Each new generated topology still requires its checked
structural binding. Latency counts enabled sampling edges with no intervening
reset, not physical time.

`pipelineComputeNext` extends the specification to arbitrary stage functions,
independent stalls, and stage-specific reset values. Its state list determines
the topology, so unequal configuration lists cannot silently truncate it.
`pipelineComputeNext_stage` proves each stage uses its predecessor's **old**
value, even when either stage stalls; length preservation and all-stage hold
are proved generally. `runState_refines` lifts a checked step binding to every
input list.

`pipelineComputeSignal_latency` proves arbitrary-depth function composition.
`pipelineComputeAdvance_output` connects that stream specification to structural
execution, and `pipelineComputeAdvance_latency` proves the resulting latency.
Actual one- and three-stage arithmetic ROHD pipelines are bound to these laws,
including independent stalls, synchronous reset, and arbitrary-run refinement.
Their latency theorem explicitly requires no stalls and no reset throughout
the run. No fixed latency is claimed under arbitrary independent stalls.
Independently clocked computation stages now have the conditional settling
refinement described below; arbitrary transaction/CDC protocols remain open.

### Ready/valid ordering, safety, and progress

[`ReadyValid.lean`](../lean/Rohd/Spec/ReadyValid.lean) separates two concepts
that must not be conflated:

- **Assertion order:** ready-then-valid, valid-then-ready, or simultaneous assertion. All three can produce the same sampled transfer.
- **Endpoint response contract:** whether a pending producer guarantees an offer independently of ready or may wait for ready, and whether a consumer guarantees ready opportunities independently of valid or may wait for valid.

`RVTrace.Transfer` requires valid and ready together at a non-reset sample.
`HoldsOffer` requires valid and the payload to persist while backpressured,
unless reset intervenes. Ready is allowed to be withdrawn; it need not be held
until valid. Source response contracts describe a pending transaction episode,
not a requirement to invent traffic when no transaction is available. These
are temporal guarantees, not prohibitions against asserting a signal sooner.
`Pending` scopes response obligations to the episode before acceptance: an
endpoint may become permanently idle after completing its transaction.

For a **direct connection**, `rv_compatible_progress` proves eventual transfer
for these contract pairs:

| Producer guarantee | Consumer guarantee | Progress |
| --- | --- | --- |
| Independent offer | Independent ready while pending | Yes |
| Independent offer | Responds to valid | Yes |
| Responds to ready | Independent ready while pending | Yes |
| Responds to ready | Responds to valid | Not guaranteed |

`rv_compatibility_exact` proves this classification is necessary and sufficient
for universal progress under these contracts. `rv_circular_wait_deadlock`
exhibits the last pair's all-low deadlock, with no reset. Separate tests prove
ready-first, valid-first, and simultaneous examples. A counterexample shows
that even infinitely recurring valid and ready do not suffice if valid is
withdrawn before acceptance.

`rv_offer_progress` is quantitative: if a persistent offer exists now and ready
occurs by a given deadline, the **same payload** is transferred no later than
that deadline. Eventual-progress results require explicit response/fairness
premises, not a time bound or an assumption that transfer itself eventually
happens.

For **nonempty elastic buffering**, the compatibility boundary is different:
empty slots advertise ready without waiting for the consumer, while occupied
output slots hold valid without waiting for ready. The specification models
each stage as `Option α`, so payload type/width and depth remain symbolic.
Kernel-checked theorems establish:

- Complete simultaneous old-state transitions and upstream ready propagation.
- Output-valid/payload stability under backpressure.
- FIFO-order conservation for arbitrary reset-free input lists, counting only accepted inputs: no loss, duplication, or reordering.
- Reset flushing of all pending transactions.
- Eventual delivery of every stored or accepted transaction, even with arbitrary intervening input traffic, when the consumer eventually responds to an offered valid output.
- `rv_buffered_waiting_progress`: a ready-waiting producer and valid-waiting consumer compose safely through a positive-depth buffer, without assuming the consumer asserts ready independently.

Identity, computation, and heterogeneous typed stages share the same
induction from one-edge transfer conservation to arbitrary reset-free runs.
Each model supplies its own step and observations; reset and progress
remain separate laws.

`rv_ready_fair_responsive` is the compositional bridge: a nonempty pipeline
turns a valid-responsive consumer into recurrent upstream readiness. Zero-depth
pass-through does **not** provide this deadlock-breaking guarantee.

[`lean_ready_valid_test.dart`](../test/formal/lean_ready_valid_test.dart) binds
actual one- and three-stage `ReadyValidPipeline` implementations with symbolic
payload widths. It proves their ready/output/next-state equations, arbitrary-run
refinement, stored-item delivery, and end-to-end buffered waiting progress.
The zero-stage implementation is separately bound as pass-through.
Widths 1, 8, and 65 share each topology's source hash. Independent ROHD/Lean/RTL
replay exercises all four endpoint-policy combinations, FIFO ordering, and
consumer backpressure; an additional parent harness checks nested wiring.

These are synchronous, two-state bindings. The unbounded-depth
specification does not verify the Dart elaborator or every generated topology.
Progress applies to reset-free episodes; reset cancels pending transactions,
and endlessly repeated resets do not imply delivery. Accepted/transfer events
are suppressed during reset even if a raw synchronous valid/ready pin remains
high until its sampling edge. Stateful/time-varying stage transformations,
all typed/reset configurations, and four-state/derived-clock protocols remain
separate work.

#### Computation-aware elastic refinement

`rvComputeStep` and `rvComputeNext` extend the elastic specification to arbitrary
fixed stage functions `Nat → α → α`. A stage computes on an advancing payload;
a stalled stage holds its already-computed value rather than computing again.
The state list determines the depth, and all stages read their predecessors'
old values.

`rvComplete` maps each occupied slot through **only its remaining stages**.
`rvComputeStep_refines` proves this normalized state refines the existing
identity-pipeline transition with fully transformed input values. The map
preserves occupancy/readiness and output observations. It is not an inverse:
stage functions can be non-injective, and equal output values remain separate
transactions.

This reuses the existing proofs compositionally, rather than reproving progress
for each arithmetic operation:

- `rvComputeRun_conservation` proves arbitrary-run FIFO ordering and multiplicity of completed results, including arbitrary stalls and simultaneous acceptance/emission.
- `rvComputeNext_refines` includes reset flushing.
- `rvCompute_accepted_progress` proves each accepted payload eventually arrives with the full ordered stage composition under a valid-responsive sink.
- `rvCompute_buffered_waiting_progress` lifts **raw producer** persistence and ready-waiting contracts through the refinement; a valid-waiting consumer still receives the correctly transformed payload.

The ready/valid tests bind actual one- and three-stage arithmetic pipelines
using addition, inversion, and multiplication. These noncommuting operations
check that stage order is substantive: a wrong-order binding is rejected.
Kernel-audited hardware theorems establish the raw next-state equation,
normalized arbitrary-run refinement, FIFO conservation using actual output
transfers, accepted-payload delivery, and raw-endpoint buffered waiting progress.
ROHD/Lean/RTL replay exercises all four endpoint-policy combinations with
backpressure and checks the transformed FIFO values independently.

The symbolic arithmetic binding seeds have widths 2, 8, and 65 and share each
topology's source hash; their Lean theorems quantify over width. A one-bit ROHD
literal `3` is already truncated to `1` during elaboration and produces a
different generated constant binding, so it is not claimed to share that source.
These computation-list proofs use one payload type. The typed-chain refinement
below also covers heterogeneous pure functions. Additional unmodeled sideband
dependencies and stateful or time-varying computations still require further
specifications and bindings.

#### Heterogeneous payload types and width-changing stages

`RVStages` describes a finite typed chain: each stage carries an explicit
function `α → β`, an `Option β` register, and a tail whose input type is exactly
`β`. Intermediate types are retained in the dependent `Slots` type; they are
not coerced to one common bit width or encoded into an untyped payload.
Types and functions may depend on several interacting natural parameters.
The zero-stage chain is an identity bypass; buffered delivery requires positive
depth.

`RVStages.complete` maps each occupied register through only its remaining
functions, producing a list of final-result values. Kernel-checked composition
then reuses the existing elastic proofs:

- `step_refines` and `next_refines` preserve old-state sampling, ready propagation, bubbles, stalls, and reset clearing.
- `conservation` and `run_conservation` preserve FIFO order and multiplicity for arbitrary reset-free runs, including lossy/non-injective functions.
- `output_stable` preserves the final offered value under backpressure.
- `accepted_deadline` delivers the fully composed result by `a + D * (B + 1)` after acceptance at `a`, under the existing valid-responsive consumer premise.

[`lean_typed_elastic_test.dart`](../test/formal/lean_typed_elastic_test.dart)
binds an actual two-slot ROHD flop/gate composition with widths
`W → V + W → K`. The first stage inverts a zero-padded concatenation; the
second extracts the `K` bits starting at `L`. A checked `BitVec.cast` transports
`W + V = V + W` without resizing. The generated `Valid` predicate is proved
equivalent to the complete declared legal region
`0 < W ∧ 0 < V ∧ 0 < K ∧ L + K <= W + V`; both input-width parameters and
the slice length/offset remain quantified together. Actual-pin bindings prove
arbitrary-run FIFO conservation and bounded delivery, not merely properties of
a reference trace. An incorrect intermediate slice is rejected.

Independent ROHD/Lean/RTL traces exercise one-bit and wide inputs, changing
intermediate/output widths, bubbles, backpressure, measured delivery deadlines,
in-flight synchronous reset cancellation, and nested module ownership with
explicit child-parameter substitutions. Each generated source has its own
symbolic binding; concrete slice names can differ across elaborations, so
these tests do not claim a shared source hash. The concrete traces supplement,
not replace, the all-parameter theorem.

This closes pure heterogeneous-stage composition at the specification level
and binds this two-stage topology. It does not prove every Dart generator,
parameter-dependent topology/field count, arbitrary stateful stage, or every
typed reset/clock layout. These hardware bindings use shared sampling edges
and synchronous reset, not a new independent-clock transaction protocol.

#### Symbolic bounded-response deadlines

`Within start bound p` requires a witness at an inclusive sample index between
`start` and `start + bound`; zero means a response at the current sample.
`SourceWithin` and `SinkWithin` give numerical versions of the endpoint waiting
contracts. Like their eventual counterparts, response obligations are scoped
to the pending transaction episode, not indefinitely after completion.
Offer persistence and reset-free operation remain necessary premises.

`RVBoundedResponse` requires the consumer to assert ready within `B` samples of
every visible output-valid offer. It does not require ready independently of
valid. Kernel-checked composition establishes:

- `rv_compatible_deadline`: compatible direct-link endpoints transfer within `S + 2 * B` samples of the episode start, where `S` bounds source response and `B` bounds sink response; both-waiting direct links remain incompatible.
- `rv_ready_within`: any nonempty elastic buffer advertises upstream ready within `B` samples under the consumer response bound, regardless of occupancy.
- `rv_head_deadline`: a payload already in the first slot is delivered before `start + D * (B + 1)` for symbolic positive depth `D`.
- `rv_accepted_deadline`: a payload accepted at `a` is delivered at some `d` with `a < d ≤ a + D * (B + 1)`.
- `rv_buffered_deadline`: a ready-waiting source and valid-responsive sink compose through a nonempty buffer; acceptance occurs by `start + S + 2 * B`, and delivery by `start + S + 2 * B + D * (B + 1)`.
- `rvCompute_accepted_deadline` and `rvCompute_buffered_deadline`: the same deadlines deliver the fully composed stage result, using the existing state refinement rather than a parameter sweep or operation-specific progress proof.

The bounds are conservative under arbitrary input traffic and backpressure,
not claimed tight for every occupancy or endpoint policy. `B = 0` recovers
the depth deadline after acceptance; a one-stage sink delaying its first ready
by exactly `B` reaches the inclusive latest permitted delivery sample.

The actual symbolic-width identity/arithmetic bindings prove accepted-input
deadlines; arithmetic bindings additionally prove bounded raw-endpoint launch
and transformed delivery. Independent ROHD/Lean/RTL traces measure acceptance
and emission indices for depths 1 and 3, response bounds 0 and 2, and
ready-waiting producers. They check the actual sink-response premise, FIFO
payloads, and inclusive boundary cases. These checks do not extend the
unbounded-depth specification proof into a proof of every Dart-generated
topology. Deadlines count sampling edges, not wall-clock time.

#### Event-history refinement of ready/valid deadlines

`RVEvent` and `rvEventNext` model explicit clock levels, synchronous reset,
input offers, and downstream readiness. Every event updates clock history;
only a low-to-high clock transition advances payload/valid state. Falling
edges, held-high clocks, and synchronous-reset pulses without a sampling edge
hold that state.

`sampled_steps` projects an arbitrary event history onto an increasing sequence
of active sampling edges. Its completeness premise explicitly prohibits
skipping an intervening active edge. `rv_event_accepted_deadline` then reuses
the existing arbitrary-depth delivery theorem: `D * (B + 1)` bounds **sampling
edges after acceptance**, not event count or elapsed time. Consumer response
is measured at these same samples, and reset must be absent at sampled edges.
An indefinitely stopped clock does not satisfy the infinite sampling sequence
premise and receives no delivery guarantee.

The event-mode identity/arithmetic bindings prove actual clock-history updates,
edge-only transitions, arbitrary event-run refinement, no-edge holding,
synchronous reset flushing at an edge, and accepted-result deadlines with
symbolic payload widths. Independent ROHD/Lean/RTL replays inject varying
numbers of held-high input/ready/reset changes between rising edges, check
transformed payloads, and exercise reset of an in-flight transaction. A negative
binding rejects incorrectly applying unconditional per-cycle transitions to
event-mode hardware.

These synchronous proofs cover a shared direct-input rising clock.
Asynchronous reset and independently clocked computations have the separate
refinements below; derived clocks, four-state protocol/event refinements, and physical
timing/CDC progress remain outside these proofs.

#### Asynchronous cancellation and recovery

`rvAsyncEventNext` tracks both previous clock and previous reset. A rising
reset assertion flushes slots even without a clock edge; reset takes priority
over a simultaneous capture. `rvAsyncObserve` masks all offers while reset is
high, including when the supplied raw state is inconsistent with reset.
`rvAsyncEventNext_release` proves that deassertion without a rising clock edge
preserves the cleared state and cannot capture the presented input.

`rv_async_event_accepted_deadline` reuses the sampling-edge composition proof
for a reset-free recovery episode. Unlike synchronous reset, **every event**
in that episode must have reset low, not merely its sampling edges. An
asynchronous assertion between samples cancels accepted-but-pending items;
there is no delivery obligation for those canceled transactions. Rebase the
event history after reset/release to prove delivery in a fresh episode.
Sampling completeness, persistent offers where required, bounded consumer
response, and continued clock edges remain explicit assumptions.

The actual one- and three-stage `ReadyValidPipeline(asyncReset: true)` identity
and arithmetic bindings prove clock/reset history updates, immediate visible
masking, assertion flushing, release persistence, arbitrary event-run
refinement, and recovery delivery deadlines with symbolic payload widths.
ROHD/Lean/RTL replays cancel an in-flight payload with the clock held high,
release reset while valid remains presented, and then deliver a different
fresh payload. A synchronous-only reset binding is rejected.

#### Independently clocked computation stages

`pipelineEventNext` models arbitrary-depth stages with separate clock levels,
history, enables, pure stage functions, and reset values. A stage reads its
predecessor's **old** value when its own enabled rising edge fires. Other
stages hold; shared asynchronous assertion resets every stage regardless of
enable, and simultaneous clock edges retain old-state semantics.

`pipeline_independent_settles` composes local stable-capture proofs. If the
input is held at `x`, reset stays absent, and stage `i` has an enabled capture
within `Bᵢ` events whenever requested, the final stage settles permanently to
the ordered stage composition within `Σᵢ(Bᵢ + 1)` events. Uniform bounds give
`D * (B + 1)`. These bounds count events in the stated digital model, not
physical time. No result follows for an indefinitely disabled/stopped stage
without its capture-response premise.

The three-stage ROHD flop composition has symbolic-width checked selective
updates, clock/reset histories, arbitrary event-run refinement, and a settling
binding. ROHD/Lean/RTL replay exercises out-of-order clocks, disabled captures,
simultaneous edges, async assertion/release, and noncommuting computations.
A parent harness checks module-boundary ownership. This is a held-value
settling theorem, **not** conservation of a stream of transactions.

`Pipeline.multi` and `ReadyValidPipeline.multi` apply any listed trigger to
**all** stages; their clock lists do not assign one clock per stage. Splitting
ordinary elastic stages across independent clocks is not a valid FIFO
refinement: `rvClockedStep_loses` proves that upstream can relinquish an item
before downstream samples it, and `rvClockedStep_duplicates` proves that
downstream can capture without upstream relinquishing it. Actual composed
one-stage ROHD ready/valid pipelines bind both counterexamples, with
independent replay. Lockstep sampling recovers the synchronous transition.
Safe multiclock transaction progress needs a separately specified CDC
ownership/acknowledgment protocol. The first such digital mailbox refinement
is described below; metastability and physical reset-release constraints are
not established here.

#### Single-entry toggle mailbox ownership

[`CdcMailbox.lean`](../lean/Rohd/Spec/CdcMailbox.lean) specifies a one-entry
mailbox with a source-owned payload register, a request toggle, an
acknowledgment toggle, and two synchronization stages in each direction.
Source acceptance requires the synchronized acknowledgment to match its
request. Receiver transfer requires a synchronized request different from its
acknowledgment. All registers observe their own domain's sampling edge and
read old state when edges coincide.

The control invariant proves that toggles cannot be reused before ownership
returns. Only the finite Boolean control is exhaustively checked; payload
type/width and arbitrary event-run lengths remain symbolic. Kernel proofs
establish:

- `cdc_conservation` and `cdc_run_conservation`: emitted items followed by the pending item equal the initial pending item followed by accepted inputs, in every reset-free run. This preserves multiplicity even when payload values repeat.
- `cdc_payload_owned`: the source cannot overwrite an outstanding payload, including while the receiver is stalled.
- `cdc_pending_progress` and `cdc_accepted_progress`: conditional delivery with the original payload, bounded by synchronization response plus receiver response; an accepted item additionally requires its initial state-update event.
- `cdc_request_settles` and `cdc_acknowledge_settles`: two ideal synchronizer stages propagate a held toggle within `2 * (B + 1)` events under bounded response of their own clock.
- `cdc_fair_pending_progress`: eventual delivery under bounded receiver-clock recurrence and an edge-coincident consumer response, without assuming future traffic after this episode finishes.
- `cdc_capacity_returns`: after receiver acknowledgment, bounded source-clock recurrence eventually restores source readiness.
- `cdc_clock_pending_deadline` and `cdc_clock_accepted_deadline`: derive numerical delivery deadlines directly from receiver-clock and edge-coincident consumer response bounds, without a separate synchronization-arrival premise.
- `cdc_clock_capacity_deadline` and `cdc_clock_roundtrip_deadline`: derive numerical source-capacity return and compose it with accepted-payload delivery.
- `cdc_reset_cancels` and `cdc_release_hold`: coordinated reset discards pending ownership and clears both crossing pipelines; release without an edge does not accept the presented input.

For an acceptance at event `a`, a receiver-clock bound `Br`, and consumer
response bound `C`, delivery occurs at some event
`a < d <= a + 1 + 2 * (Br + 1) + C`. After emission at `d`, source readiness
returns at some state
`d + 1 <= r <= d + 1 + 2 * (Bs + 1)`, where `Bs` bounds source-clock response.
Thus `r <= a + 2 + 2 * (Br + 1) + C + 2 * (Bs + 1)`. These are event-index
bounds, not sampling-edge counts or physical-time bounds. Each clock response
is inclusive (`B = 0` permits an edge immediately); each captured register
value becomes visible in the next state. The consumer response must include
an actual receiver edge, not just a ready pulse between edges.

`register_event_capture_until` and `two_stage_clock_within` compose the
crossings using only finite-window stability. Pending ownership keeps the
request/payload fixed until transfer; an idle mailbox keeps its acknowledgment
fixed until capacity returns. Neither theorem requires those values to remain
unchanged after completion. The returned readiness is an existential witness,
so later source offers/acceptances do not invalidate the deadline. Reset must
remain low throughout the episode, including events between clock edges.

[`lean_cdc_mailbox_test.dart`](../test/formal/lean_cdc_mailbox_test.dart) builds
a **test-only** ROHD composition of flops and gates; it adds no production CDC
component or claim about arbitrary CDC circuits. Symbolic-width bindings
check actual input/output transfers, event updates, clock/reset histories,
reachable control/reset invariants, arbitrary-run FIFO conservation, actual
accepted-payload delivery, numerical actual delivery/source-readiness deadlines,
and their round-trip composition. Widths 1, 8, and 65 share the generated source
hash.

ROHD/Lean/RTL replays check independently paced clocks, backpressure, changing
unaccepted input values, two synchronization stages, cancellation of a
pending request, and delivery of a different payload after reset. A nested
parent exercises port ownership. A negative binding rejects a crossing stage
that has only synchronous reset and can retain a stale acknowledgment when
reset asserts without a source edge.

Additional replays measure actual ROHD transfer/readiness times with equal and
unequal clock periods, coincident old-state updates, backpressure, and early
next offers. They check clock/consumer response premises over the consumed
finite windows and attain both numerical boundaries, including the
post-emission state-update event. The same vectors independently agree with
Lean and generated RTL.

The reset proof requires a **shared coordinated asynchronous reset** covering
the payload, request/acknowledgment registers, and all crossing stages.
`ResetConsistent` records the cleared raw state after assertion; initialization
and event updates preserve it. Physical hardware still requires reset before
relying on initialized state. Recovery proofs rebase to a reset-free episode;
an intervening assertion cancels delivery obligations.

These are ideal two-state digital proofs of bundled-data ownership, not
metastability, placement, timing closure, or asynchronous reset-release safety.
Unilateral domain reset needs a separate epoch/reinitialization protocol.
Clock-derived numerical bounds are now proved; they are not claimed globally
optimal for every clock phase or parameter tuple. Multi-entry asynchronous
FIFOs and other CDC protocols remain separate work.

### Clock-event and asynchronous-reset semantics

The default model treats a step as an assumed sampling edge. Enable
`LeanSynthesizer(eventDriven: true)` to instead consume individual input events.
This option composes with explicit dependent widths or `genericWidths`.

The model stores previous trigger levels, initially zero. Flip-flops and
`Sequential` blocks update only when their declared edge occurs. Asynchronous
assertion updates the stored value without a clock edge; releasing reset alone
does not restore the old value or capture new data. Different registers may
use independent positive or negative clock edges.

`cycle.out` observes the pre-event state. Four-state event models and dynamic
asynchronous reset values do not apply a reset-level output mask; legacy
two-state constant resets retain their visible reset level.
`cycle.next` / `step` processes the event. `run` returns settled post-event
outputs, and `runState` processes the entire input-event
list. Event vectors therefore must include every relevant trigger transition,
not just one sample per cycle. Data must be stable around triggering events;
these are ideal digital event snapshots, not setup/hold or metastability
proofs.

[`lean_clock_events_test.dart`](../test/formal/lean_clock_events_test.dart)
kernel-checks capture, no-edge hold, reset priority, asynchronous assertion
between edges, and persistence after deassertion for `BitVec (W + V)` state.
It also proves independence of positive- and negative-edge registers.
Event-vector replays compare Lean, ROHD, and generated SystemVerilog, including
payload changes while clocks are held high/low and reset transitions between
edges.

#### Four-state synchronous clock events

`LeanSynthesizer(eventDriven: true, fourState: true)` now supports synchronous
direct-input triggers, including positive and negative edges. Previous clocks
are full `LV 1` values, initially known zero, not Boolean approximations.
`LV.edge` implements SystemVerilog's rules: `0→1`, `0→X/Z` and `X/Z→1`
are positive edges; the dual transitions are negative edges. Held values
and `X↔Z` are not SystemVerilog edges. Both data rails are sampled or held
according to the selected edge and the RTL register-control interpretation.

ROHD's existing simulation semantics are deliberately **preserved**, not
changed to match SystemVerilog. A changed trigger whose previous or current
value is invalid poisons its ROHD receivers, including on an `X↔Z` transition
that is not an RTL edge. A held invalid trigger does not execute merely
because data changes. `Spec.FourEvent` separately models that behavior and
the RTL interpretation. Its kernel-checked laws prove no-edge/held-clock
behavior, invalid-trigger poisoning, the exact all-X agreement coincidence
for a changed invalid trigger, and arbitrary-event-run agreement from equal
initial state when triggers and reached controls are known. Payloads may
still contain X/Z. This does not claim agreement for every event history.

[`lean_four_state_events_test.dart`](../test/formal/lean_four_state_events_test.dart)
binds both polarities and complete trigger history in root and nested
hardware over symbolic payload/reset-value widths, then lifts the bindings
to arbitrary finite event lists. Independent raw Icarus and ROHD replay at
widths 1, 8 and 65 checks all sixteen clock-state pairs. Each RTL edge witness
starts with zero contents and stable one data, so a wrong edge cannot hide
behind an unchanged payload. Replay also checks held X/Z clocks, X/Z data,
unknown enables, reset priority and recovery. The distinct startup states
and all raw X/Z outputs are retained, not corrected. False binary-only edge
and ROHD partial-edge-capture claims are rejected. A separate symbolic step
binding and raw RTL replay check Boolean OR-composition of independently
clocked positive/negative triggers.

#### Four-state asynchronous-reset events

The same four-state event mode supports asynchronous-reset triggers with
literal or driven reset values for both `FlipFlop` and `Sequential`, including
negative-edge clocks and active-low resets. It stores both previous clock and previous reset as
`LV 1`. Either the declared clock edge or a SystemVerilog positive reset edge
executes the reset-priority body. Thus `0→X/Z` on reset can execute a body
without selecting its reset branch; reset release alone does not capture.

Four-state event outputs expose **stored state**, not a reset-level override.
This matters even when reset is currently a known one: a transition involving
an invalid clock may have left ROHD's register poisoned. A continuous reset
mask would hide that observation and would not implement the event contract.
Existing constant-reset two-state and sampled-cycle visibility is unchanged;
new dynamic asynchronous values expose stored state in either event mode.

`Spec.FourAsync` separately specifies RTL and ROHD transitions. If either
trigger changes, ROHD checks **both** triggers, including an unchanged invalid
clock or reset. Invalid trigger history poisons the receivers before reset
priority is considered. If neither changes, data-only events hold state even
with invalid triggers. Kernel-checked symbolic laws establish these regions,
the exact all-X agreement coincidence for invalid-trigger execution, and
arbitrary-run agreement from equal initial states with known trigger histories
and known reached controls. Payloads and reset values need not be known.

Recovery is not an unconditional reset-level claim. The proofs first normalize
clock and reset to known zero, then assert reset with the clock held known.
This erases arbitrary earlier backend divergence and arbitrary initial
clock/reset histories. A subsequent arbitrary finite safe-control event
suffix agrees, including when the reset value itself contains X/Z.

The event tests bind root/nested primitive positive-edge and procedural
negative-edge hardware, complete trigger histories, arbitrary runs and
unmasked output visibility over symbolic width. Bound reset constants are
zero, uniform X and uniform Z. Raw independent RTL and ROHD replay checks all
sixteen reset-state pairs at widths 1, 8 and 65 for zero reset, plus X/Z reset
constants at width 8. Additional events cover held-invalid other triggers,
poison while reset is asserted, unknown enables, release, and recovery by
valid capture. Startup states and raw X/Z observations remain unmodified.
False reset-level masking and recovery-through-an-invalid-clock claims are
independently rejected.

#### Reset forms and typed reset layouts

The supported digital forms now include synchronous/asynchronous reset,
active-high/active-low polarity, literal/constant-port/dynamic reset values,
and scalar/structured/typed-array registers. Dynamic asynchronous values require
`eventDriven: true`: an assumed sampling-edge model cannot reconstruct their
between-edge capture history and diagnoses the required option explicitly.
Synchronous dynamic values remain supported in sampled mode too.

For example, `flop(clk, data, reset: ~resetN, resetValue: resetValue,
asyncReset: true)` accepts an active-low reset and a driven reset-value port.
Reset assertion or a clock edge samples the then-current reset value with
reset priority, regardless of enable. Changing only that value while reset
is asserted **holds the stored value**, rather than following it continuously.
Constant reset-value ports use the same value/width path as literal constants.

Only reset inputs may pass through inversion in event mode; derived clocks
are still rejected, even when the block also has an asynchronous reset.
Trigger history records the actual inverted signal, initially low. It does
not replace an inverter with a Boolean edge-polarity shortcut or cancel
inverters: four-state NOT maps Z to X. The physical reset-pin X/Z stimuli and
raw observations are retained. The generated bindings and the ROHD reference
use that actual reset expression.

Typed reset-value ports retain their recursive structure and array layout.
Structured flops connect corresponding reset leaves rather than freezing
concrete packed offsets into their symbolic leaf wiring. Typed and packed
reset-port forms have distinct RTL definition identities.
[`lean_reset_layouts_test.dart`](../test/formal/lean_reset_layouts_test.dart)
binds each field's step and arbitrary-run history over independent `W` and `V`,
with region `0 < W ∧ 0 < V`. It exercises root/nested structured typed arrays,
synchronous/asynchronous reset, both polarities, primitive positive-edge and
procedural negative-edge implementations, and dynamic/literal reset values.
This proves fixed-layout field histories, not every variable-count generator
or a new universal typed protocol contract.

Raw scalar replay checks dynamic asynchronous capture and held-value changes
in two/four-state modes, both reset polarities, and widths 1, 8 and 65. In
four-state mode every physical reset-state pair is replayed at each width.
Typed replay additionally checks heterogeneous mixed X/Z reset fields,
field order, disabled reset priority, release, invalid controls and recovery
at `(W,V) = (1,2), (8,3), (65,2)`, plus a two-state typed replay.
Every event is retained; only the existing two-state guard convention omits
unrepresentable startup X/Z output comparisons. Four-state checks do not
repair or omit X/Z observations.
ROHD's existing dynamic-async-reset synthesis warning still applies: digital
event support does not promise implementation by every physical reset cell.

Current event-mode limits are explicit:

- Clock triggers must connect directly to module inputs. Reset triggers may additionally use inversion; other derived/gated trigger logic is rejected rather than approximated.
- Glitches, delta-cycle feedback, trigger/data races and physical clock-domain-crossing behavior are not modeled. Data/control changes must settle separately from trigger events. The sampled four-state register histories below remain distinct from the direct-trigger event proofs above.
- Physical-register deposition/capture omits trigger history, so those APIs reject event models. Use complete input-event vector replay instead.

#### Four-state independent-clock composition

[`Spec.FourPipeline`](../lean/Rohd/Spec/FourPipeline.lean) composes arbitrary
finite stage counts, symbolic payload widths and pure per-stage functions.
Each stage has its own clock polarity, synchronous/asynchronous reset, enable
and driven reset value. All stages sample their predecessor's **old** stored
value, including on coincident edges; this is not combinational propagation
through several registers in one event.

Separate RTL and ROHD transitions retain the invalid-trigger differences
described above. Kernel-checked arbitrary-run agreement requires equal initial
state, known trigger histories and known reached reset/enable controls.
Payload and reset-value rails may contain arbitrary X/Z. Local held-trigger
laws need no payload definedness, and a changed invalid clock poisons the ROHD
stage. Captured upstream poison propagates when the stage function preserves
all-X; a pure function may instead deliberately overwrite or mask it.

Mixed-reset recovery has three phases: normalize clocks to their inactive
levels with reset deasserted, assert reset while holding those clocks, then
supply each stage's sampling edge while reset remains asserted. Reset values
stay fixed across these phases; enables may be unknown because reset takes
priority. The complete pipeline reaches the stated reset values from arbitrary
initial state and arbitrary divergent prefixes, then agrees across an arbitrary
safe suffix. Resetting one stage alone does **not** flush a stalled downstream
stage or establish a transaction-cancellation protocol.

In a reset-free, known-trigger/reached-control episode, a stable source and
per-stage bounded **enabled capture** response imply eventual permanent
settling, for either interpretation and arbitrary initial payloads. The proof
reuses `pipeline_independent_settles`; the bound is
`pipelineEventDelay bounds depth`, or `depth * (bound + 1)` for a uniform bound.
Clocks need not run together and payloads need not be two-state. Reset or
unbounded stalls break these premises; recovery starts a new episode.

[`lean_four_state_pipeline_test.dart`](../test/formal/lean_four_state_pipeline_test.dart)
binds a three-stage typed hardware composition, both root and nested, over
independent `W`/`V` fields with region `0 < W ∧ 0 < V`. It includes a synchronous
positive-edge stage, a procedural negative-edge/asynchronous active-low stage,
and a primitive positive-edge/asynchronous active-high stage; reset values
mix driven typed ports and a literal. Fieldwise NOT transformations preserve
the type and implement the stated four-state Z-to-X behavior. Full state and
trigger-history projections bind steps, arbitrary runs, backend agreement,
mixed-reset recovery and bounded settling.

Independent raw RTL and ROHD event replays at `(W,V) = (1,2), (8,3), (65,2)`
retain their distinct startup states. They check coincident-edge old-state
sampling, X/Z payloads, stalls, downstream poison, held-invalid-clock reset
failure, local versus downstream recovery, and final independent captures.
The three recovery frames are separately checked against the symbolic reset
contract. False same-event propagation, unrestricted backend agreement and
local-reset-flush claims are independently rejected.

This is held-value computation, **not** a lossless streaming or physical CDC
proof. The arbitrary-depth specification does not certify every generated
hardware topology: these structural bindings have three stages and two fields.
Trigger/data races and general derived clocks/reset logic remain excluded.

### Symbolic and event-aware child contracts

`LeanModel.abstracted` now supports both symbolic-width modes and two-state
event models. Written combinational contracts retain dependent port types;
reference-module contracts preserve state and previous-trigger levels.
Parent links instantiate child hypotheses with the parent's parameter
expressions and pass required validity evidence.

Written and reference contracts also support four-state models with concrete
or inferred symbolic widths. Written types/imports retain both `Rohd.LV` rails;
reference-state maps and parent links preserve X/Z semantics. Kernel-audited
tests cover symbolic combinational cuts and sequential reference composition.
A false double-NOT identity is rejected because NOT normalizes Z to X.
Explicit dependent-width four-state models are also supported, including
checked dual-rail width transports, symbolic forward/reversed slices,
concatenation, replication, fixed structured field layouts and child parameter
substitutions. Direct-trigger synchronous and driven/literal asynchronous-reset
four-state event histories are supported as described above. Written
no-default Case/CaseZ cuts now compose with enabled storage reference cuts
over independent symbolic pattern-run and payload widths. Kernel-audited
bindings cover synchronous/asynchronous and active-high/low resets, preserve
both rails and previous trigger levels, and lift one-step correspondence
through arbitrary settled event lists. Initialization correspondence is
proved separately before the initialized-run theorem; it is not assumed
for every user-supplied state map. Parent links discharge child validity
conditions from the parent's declared region.

`LeanChecks.addContractChecks(model, kernelChecked: true)` audits both
the parent-link theorem and every child-refinement theorem, not just the
parent's final claim. Symbolic contracts can supply multiline proof tactics.
The default remains finite solver-backed checking; requesting a kernel audit
does not convert a solver proof into a kernel-only proof.

### Reusable four-state primitive contracts

`Rohd.Spec.Bitwise` supplies width-independent bit-value and exact definedness
contracts for NOT, AND, OR, XOR and all three reductions. `BitKnown`,
`BitZero` and `BitOne` describe individual input bits:

- NOT preserves bit definedness; its one bits are precisely the known-zero input bits.
- AND is defined at a bit when both inputs are known or either input is a known zero; OR has the dual known-one region.
- XOR is defined exactly when both inputs are known, with its one bits given by their differing values.
- AND reduction is zero exactly when some input bit is a known zero; otherwise it is one for a known input and X for an unknown input. OR reduction has the dual known-one rule.
- XOR reduction is defined exactly when the entire input is known, and then computes the symbolic parity fold.

All bitwise results exclude Z. `normalize` preserves known bits and X but
converts Z to X; both double NOT and XOR with zero implement this normalization.
The laws include empty-vector reduction identities, although the bound
hardware families declare the legal region `W > 0`.

Root/nested generated bindings and kernel audits cover every legal width and
both rails. Independent raw ROHD/SystemVerilog/Lean replay exhausts widths 1
and 2 and crosses known, X/Z and mixed controlling-bit inputs at widths 8 and
65. No invalid output is filtered. Explicit-parameter XOR reduction uses a
symbolic fold even when the configured seed has one bit; seed-sized unrolling
is not a universal proof. A false double-NOT identity is rejected.

Downstream projects import these sources through the packaged Lake dependency,
not copied theorem files. `rohdEventTrace` from `package:rohd/lean.dart` exposes
the same settled, raw event replay used by ROHD's tests. Pair it with independent
RTL replay and the appropriate RTL/ROHD event specifications; startup values
and unsafe-control disagreements must remain visible. Arbitrary-run theorems
still need a checked one-step binding and, for initialized claims, a separate
initial-state correspondence.

### Four-state definedness and exceptional operation regions

`Rohd.Spec.FourStateRegions` proves value-region contracts over arbitrary
widths, independently of the natural-parameter viability predicates:

- A positive-width guarded arithmetic result is fully defined exactly when its guard holds. Zero-width vectors are excluded from this equivalence because they have no unknown bits.
- Division and remainder have three exhaustive, pairwise-disjoint regions: both operands known with a nonzero divisor; both known with a zero divisor; or at least one unknown operand. The normal region produces the corresponding `BitVec` result, and either exceptional region produces all X. Fully known operands alone do not justify division/remainder equivalence with a two-state model.
- A dynamic selection is defined exactly when its index is known, in range, and selects a known payload bit. Other payload bits need not be known. An unknown or out-of-range index produces X; an in-range selection preserves both rails, including a selected Z.
- Every representable known index is in range exactly in the interacting width region `2^I ≤ W`. The complementary region `W < 2^I` has a representable out-of-range index. These are kernel-checked quantified results, not sampled width sweeps.
- A mux with a known selector needs only its selected branch to be defined. With an unknown selector, each output bit is defined exactly when both corresponding branch bits are known and equal; the whole output is defined exactly when both alternatives are fully known and equal. Identical known alternatives determine the value for every selector state.
- Equality/inequality have three exhaustive, disjoint value regions: a known-bit mismatch determines false/true despite unknown other bits; fully known equal values determine true/false; otherwise both comparisons produce X. Their exact definedness is a known mismatch or two fully known operands. All four unsigned ordering comparisons instead require both operands to be fully known; an unknown operand produces X even if some bits suggest an ordering.
- Logical shifts require only the retained source bits to be known, not the entire payload. For a known amount `k`, a left shift retains source bits `j` with `j + k < W`; a right shift retains bits with `k ≤ j < W`. Arithmetic right shift additionally requires a known sign. These give exact full-output definedness conditions for positive widths and arbitrary independent amount width `S`.
- Unknown amounts produce all X; known zero amounts preserve both rails exactly. Known amounts at least `W` produce known zero for logical shifts, even from an all-X/Z payload, while arithmetic overshift replicates the sign's full four-state value. Unknown, zero, positive in-range and overshift amount regions are exhaustive and disjoint for positive widths. The existing capacity theorems classify when an overshift amount is representable: exactly `W < 2^S`.
- Power is defined exactly when both operands are known, with its value equal to natural exponentiation modulo `2^W`. A known zero exponent yields one, including `0^0`; a known zero base with nonzero known exponent yields zero; a known one base yields one for every known exponent. An unknown operand still produces X, including an unknown base raised to zero or one raised to an unknown exponent.

Actual generated models are bound to these contracts for division, remainder,
addition, multiplication and dynamic indexing, with exact legal generator
regions and checked dual-rail wiring/width transports. Nested structured
fields retain their invalid rails. Independent ROHD/Lean/Icarus replay compares
every output, including X/Z, at widths 1, 8 and 65, with zero divisors, unknown
operands/indices, index boundaries and partially unknown payloads. A false
claim that a known zero-divisor result is defined is rejected. This replay
exposed scalar `IndexGate` RTL ignoring its index; scalar RTL now explicitly
returns X for unknown/out-of-range indices, matching ROHD simulation.

Symbolic mux/comparison bindings also cover root and nested modules and every
selector/operand value at each legal width. Their replay includes all scalar
four-state assignments, 8/65-bit partial values, unselected unknown branches
and known mismatches at the most significant bit. The backend boundaries are
proved explicitly rather than hiding them by correcting expected outputs:

- The existing Lean mux merge changes shared Z bits to X when its selector is unknown, whereas ROHD and Icarus preserve those Z bits. `lvMuxPreserveZ` models that observed merge. It agrees with `LV.mux` exactly when the selector is known or the two alternatives have no shared Z bit. With an unknown selector the invalid rails are equal, and the XOR of their value rails is exactly the shared-Z mask. Consequently their full-output definedness conditions are identical even in the value-disagreement region.
- ROHD's equality/inequality evaluators produce X for any unknown operand, while the Lean model and generated RTL can resolve a known-bit mismatch. They agree exactly when both operands are known or there is no known mismatch. The current simulator behavior is retained; this milestone does not claim universal ROHD/Lean/RTL value equivalence.

The replay checks raw outputs against the separate reference interpretations,
checks the generated model against RTL on every non-mux output, and asserts
both agreement and disagreement for the mux using its exact region predicate.
No X/Z output is filtered out or rewritten to make the check pass. False
claims that an unknown mux selector or any unknown equality operand must
always produce X are rejected.

Shift/power root and nested bindings quantify over independent payload and
amount widths. They include all three dynamic shifts, specialized constant
zero/one shifts, exact definedness and overshift values, and the known
zero-exponent power law. Raw ROHD/Lean/Icarus replay covers widths 1, 8 and 65;
the `W = 2^S` capacity boundary and representable overshifts; 130-bit amounts including their
maximum value; unknown amounts; dropped unknown high/low bits; all four sign
states; and power zero/one and modular-overflow cases.

Arithmetic right shift has a retained simulator difference:
`lvSarRohd` models ROHD changing an invalid sign's new fill bits to X, while
`LV.sar` and generated RTL preserve a sign Z. For positive widths they agree
exactly when the amount is unknown, the known amount is zero, or the sign is
not Z. Their invalid rails and definedness conditions always agree. Replay
checks the exact raw results of both interpretations, including the
disagreement region; no simulator semantics were changed or expected outputs
rewritten. False claims that unknown data must remain X after a logical
overshift, or that a zero power exponent bypasses unknown inputs, are rejected.

`Spec.IfTree` proves conditional-control regions for arbitrary finite,
fully assigned If/Else decision trees and symbolic payload widths. Each
receiver has its own tree: only controls reached along that receiver's
decision path must be known. RTL follows the else subtree for an X/Z
condition; ROHD instead immediately poisons that receiver with all X.
The exact refinement is ROHD = RTL when all reached controls are known,
and ROHD = all X otherwise. Consequently the backends agree exactly when
all reached controls are known or the RTL result already equals all X.
For positive widths, the ROHD result is fully defined exactly when both
the reached controls and the RTL result are fully defined. The known-control,
all-X coincidence and genuine-disagreement regions are exhaustive and disjoint.

Root and nested hardware bindings cover nested If, priority If/ElseIf,
default-before-If without a latch, independent receivers, untouched outputs
and identical branches. Raw ROHD/Lean/Icarus replay at widths 1, 8 and 65
checks all scalar control assignments with known, X/Z and partially unknown
payloads, including unreachable unknown controls. Identical known branches
do not cancel ROHD poisoning, and an unknown If is not a mux merge; both
false claims are rejected. The arbitrary-tree theorem is independent of
tree depth/topology, while these generated-hardware bindings certify only
the stated topologies. Case/CaseZ symbolic matching, latches and four-state
event histories are not covered by this tree.

`Spec.CaseChain` separately proves first-match Case/CaseZ regions for
arbitrary finite arm lists and payload widths, with a fully assigned default.
Ordinary ROHD Case requires a known selector and known patterns only through
the first matching arm. Later invalid or duplicate patterns are irrelevant
once an admissible match is found. Generated RTL compares all four states
exactly instead; `Case(exactMatch: true)` follows that interpretation in ROHD
too, without knownness restrictions. Explicit dependent-width four-state
ordinary/exact Case models now support independent symbolic selector/pattern
width `S` and payload width `W`.

For CaseZ, ROHD still rejects an unknown selector before matching, and permits
constant pattern bits only when they are known or Z. A quantified per-bit law
characterizes this no-X condition. The one-sided ROHD wildcard comparison
equals RTL's two-sided Z-wildcard comparison whenever the selector is known;
selector Z is not an excuse to bypass ROHD's selector check. Dynamic invalid
patterns are not constant wildcards. CaseZ translation still requires constant
items. Four-state explicit parameterization can attach a `LeanCaseZPattern`
to each item through `LeanParameterization.caseZPatterns`: an ordered,
most-significant-first list of symbolic-width 0/1/X/Z runs. Synthesis checks
the complete configured width and both rails, rejects unused declarations,
and does not infer a family from a sampled numeric constant. Individual runs
may have width zero, while the bound selector remains positive-width.
Unannotated patterns retain concrete selector/pattern widths. Root/nested
bindings include independently symbolic overlapping ones/Z runs and an
inadmissible X run, in addition to the earlier concrete patterns.

The arbitrary-list poisoning refinement gives exact agreement and positive-width
definedness regions: the selector check and every reached pattern check must
pass, or ROHD produces all X. Agreement also occurs when RTL already produces
all X. Root/nested hardware bindings and raw ROHD/Lean/Icarus replay at payload
widths 1, 8 and 65 cover exact X/Z matches, misses/defaults, overlapping and
duplicate matches, unreachable invalid patterns and partial/high-bit values.
False last-match, selector-Z wildcard-equivalence and known-selector-alone
claims are individually rejected. The following unique-case refinement is
separate from these first-match proofs.

`Spec.CaseChain.uniqueScan` models `ConditionalType.unique` with a fully
assigned default. Unlike ordinary Case, ROHD keeps examining patterns after
the first match. An inadmissible later pattern or a second match poisons the
receiver, even when both matching branches assign identical known values.
The kernel-checked scan refinement quantifies over arbitrary arm-list length
and payload width. Its safe region is exactly: the selector check passes,
every pattern is admissible, and at most one pattern matches. The match-count
regions zero, one and two-or-more are exhaustive and disjoint. With a default,
zero matches is permitted and returns that default; two-or-more always
produces all X in ROHD.

The unique-case agreement and positive-width definedness theorems use this
safe region, with the same all-X agreement coincidence as the first-match
theorem. Root/nested hardware bindings cover ordinary and exact unique Case
with independent symbolic selector/payload widths, plus unique CaseZ with
concrete overlapping patterns and symbolic payload width. Raw replay checks
duplicate known and exact X/Z matches, identical matching data, late invalid
patterns, zero-match defaults and CaseZ overlaps at widths 1, 8 and 65.
False claims that identical branches cancel ambiguity or that unique Case
can ignore an invalid pattern after a match are rejected independently.
The generated Lean model and Icarus simulation retain the first source-case
branch when multiple patterns match, whereas ROHD poisons it. A unique-case
violation is outside the uniqueness promise supplied to RTL synthesis;
these disagreement observations do not constrain an optimizer's behavior
under a violated promise.

`Spec.CaseChain.noDefaultSafe` completes the no-default regions when an
earlier assignment supplies the receiver's prior value. Ordinary Case permits
a miss and retains that value. Priority and unique Case additionally require
at least one match; unique Case still requires every pattern admissible and
at most one match. `rohdNoDefault` has exact poisoning, agreement and
positive-width definedness theorems over arbitrary arm lists. A priority or
unique miss retains the prior value in RTL but produces all X in ROHD.
Agreement outside the safe region is precisely the all-X coincidence.
Root/nested symbolic bindings and independent raw ROHD/Lean/Icarus replay
cover ordinary/exact/priority/unique Case and CaseZ, misses, ambiguous matches,
invalid selectors/patterns, partial payloads and zero-length pattern runs
through 65-bit selectors/payloads. A false unconditional prior-value contract
is rejected.

These are fully assigned combinational receivers, not inferred latches.
Latch semantics, arbitrary nested procedural-body refinements and universal
correctness of every Dart case-list generator remain outside these proofs.

`Spec.FourRegister` extends the receiver-specific tree interpretation to
synchronous enabled registers with symbolic-width data and reset-value inputs.
It distinguishes RTL's unknown-control fallthrough/hold behavior from ROHD's
reached-control poisoning. For positive widths, a kernel-checked Boolean
recurrence gives exact full-register definedness after **any finite input
history**, starting from arbitrary four-state contents. A known asserted reset
ignores the enable, but only yields a defined register if its selected reset
value is defined. Enabled capture likewise preserves both data rails, including
X/Z; disabled cycles preserve the previous rails, including any poison.

Equal initial rails and known reached controls suffice for whole-history
backend agreement, without requiring known payloads. Known current controls
alone do not repair a divergence inherited from earlier cycles: disabled
intervals preserve it for arbitrary lengths. Separate reset and enabled-capture
recovery theorems erase arbitrary prior divergence and arbitrary prefixes,
then establish agreement through any suffix with known reached controls.
The overwriting value may itself contain X/Z; agreement is not the same as
definedness.

Root/nested scalar-flop bindings prove the generated next-state projection
and arbitrary-run refinement for all positive widths. The ROHD history
interpretation has its own exact-definedness theorem and independent raw
transition checks; it is not substituted into the generated RTL model.
Raw sampled ROHD/Lean/Icarus replay at widths 1, 8 and 65 preserves the tested
ROHD all-Z startup versus the model/RTL all-X startup, then checks poison
persistence, multi-cycle stalls, reset priority, dynamic X/Z reset values
and capture/reset recovery. False claims that stalls repair poison, unknown
reset loads data in ROHD, or an asserted known reset always produces known
data are rejected independently.

These sampled-cycle proofs are separate from the direct-trigger event model
above. Further typed protocol/schema refinements, arbitrary procedural state machines,
derived clocks and physical initialization/timing remain separate work.

Uniform symbolic X/Z constants expand with their declared width. Mixed
invalid-bit constant patterns require a checked CaseZ run schema or must
retain concrete widths; undeclared symbolic patterns are explicitly rejected
rather than freezing the concrete seed's invalid mask. Explicit
parameterization also does not by itself prove
how every Dart generator changes topology or constants with its parameters.

These proofs do not establish full symbolic four-state equivalence for all
operations or user modules. Further composed four-state contracts,
state-history and typed-register refinements,
and net resolution remain separate work. Power's symbolic mathematical laws
also do not certify the Dart evaluator's resource use or universal numeric
accuracy for arbitrarily large concrete exponents. Existing
fixed-model four-state checks and documented simulator differences still apply.

Reference modules must preserve the implementation's symbolic parameter names,
port-width expressions and validity-argument interface. The generated proofs
also have to establish any required reference-region validity; concrete seed
port equality is insufficient. Parent-to-child parameter renaming remains
supported through the normal `children` mapping.

Use `LeanContract(proof: ...)` or `LeanContract.reference(proof: ...)` for
width-independent refinement tactics. The default remains `bv_decide` for
existing finite contracts. This customization supplies a proof attempt, not
an assumption. Every child refinement and the parent's conditional link must
still pass Lean checking. The default state map copies same-named registers
and history fields; custom maps must account for the complete reference state.

Tests kernel-audit a four-parameter arithmetic gate contract and an event
register contract, their parent links, and arbitrary-event-list state
refinement via `runState_refines`. Corrupting clock history is rejected.
So is a reference whose viable region holds at the seed but does not follow
from the implementation's symbolic region.
These refinements start from corresponding states: they do not automatically
prove that a custom map sends hardware `init` to reference `init`. Prove that
separately before claiming an initialized-run equivalence.

`LeanSynthesisResult.modelStateElements` exposes the logical state, including
history, for proof mappings. Physical-state capture deliberately continues to
reject event models because trigger history is not a hardware register.

## Proof composition on repository examples

[`lean_examples_test.dart`](../test/formal/lean_examples_test.dart) proves
properties of the actual example modules rather than substitute DUTs:

| Module | Established property | Parameter scope |
| --- | --- | --- |
| `TreeOfTwoInputModules` | Addition-tree output equals the sum of its leaves, using child sum lemmas | Symbolic payload width; checked structures with 1, 2, 3, 5, 16, and 33 leaves; addition only |
| `MacUnit` | Product plus aligned accumulator after two enabled edges; full-state hold and reset | Symbolic payload width; bindings checked for reuse at widths 1, 2, 8, 65, and 200 |
| `Counter` | Refinement to the counter specification on arbitrary runs | Separately bound widths 1, 2, 8, 65, and 200; no symbolic-width reuse because no input carries that width |
| `OvenModule` | Reset, paused timer hold, pause priority, and completion at the timer threshold | Actual fixed configuration; parent uses a checked sequential counter contract and explicit state mapping |
| `CoeffBank` | Correct coefficient selection at every address, including zero for unused addresses | `(taps, width)` = `(1,1)`, `(2,4)`, `(3,8)`, `(5,65)`; coefficient data universally quantified |
| `FilterController` | Legal-state invariant on arbitrary runs after reset; drain-threshold transition and done outputs | Drain cycles 0, 1, 5, and 255 |
| `FilterChannel` / `FilterBank` | Channel reset/zero/valid laws and composed bank reset to zero data, invalid outputs, done low, controller idle | `(taps, width, channels)` = `(1,1,1)`, `(2,4,2)`, `(3,8,2)` |

Tree proofs unfold each parent definition and apply child lemmas. Bank reset
proofs use channel/controller lemmas without unfolding their datapaths.
The oven proof separately checks the child refinement, state map, and hardware
link; a deliberately incorrect mapping is rejected even though the abstract
parent properties still hold. Thus composition is useful only when its child
premises and their connection to the hardware are discharged.

The tree, MAC, counter, coefficient, oven parent, and bank-reset results include
kernel audits. Controller state preservation uses the existing finite-bitvector
decision procedure, followed by induction for arbitrary runs; it is not claimed
as a search-free, kernel-only result.

## Current priorities and acceptance criteria

The priority is generator parameter-space correctness, not additional FIR
functional properties. External RTL validation is deferred.

1. **Dependent symbolic widths.** Preserve multiple independent parameters and expressions such as `W + V`, `W * N`, and slice lengths/offsets. Do not recover parameter relationships by guessing from equal concrete widths.
2. **Viable regions.** State interacting constraints explicitly, for example `0 < W`, `0 < N`, `0 < K`, and `L + K <= W`. Prove behavior for every parameter tuple satisfying a region's assumptions. Region membership predicates alone are not evidence: coverage of the declared legal domain and compatibility of region boundaries need separate proof obligations.
3. **Compositional bindings.** Carry parameter expressions and assumptions through child ports and state. A child theorem must be instantiated with the parent's actual expressions; sampled layouts and truncating width conversions must not stand in for that binding. Changes in generated topology still require their own checked structural bindings.
4. **Clock and reset semantics.** Distinguish designated clock edges from arbitrary input changes, prove holding behavior without a triggering event, and state reset/enable priority. Cover synchronous reset at its clock edge and asynchronous assertion between edges, persistence after assertion, and deassertion without an unintended data capture. Explicitly identify unsupported clock/reset combinations rather than extend a per-cycle theorem to them.

The default transition-system proofs still assume sampling events. The opt-in
event mode establishes the specific edge/reset properties above; it is not a
general proof of arbitrary clock-generation or clock-domain-crossing behavior.

### Remaining proof gaps

This is not a claim that every ROHD module and legal parameter configuration
has been proved. The source inventory checks accounting, not correctness.
Remaining work includes:

- Further generator bindings for heterogeneous/stateful maps and arbitrary variable heterogeneous field-type schemas; recursive typed schema/array codecs, bounded generator-time selections, flattened and arbitrary-rank per-axis runtime selection, uniform stateless element maps, checked rank-two transposes, general inverse-certified index-expression permutations, nested heterogeneous array counts, whole-array mux/flop families and count-parametric independently clocked/reset register banks now have checked bindings. Unsupported seed-sized element unrolling is rejected rather than certified.
- Multi-entry/unilateral-reset CDC protocols, stateful ready/valid stage transformations and remaining typed/reset configurations and topology bindings; pure heterogeneous-type elastic composition, FIFO safety/progress, symbolic deadlines, synchronous/async recovery event refinement, independently clocked held-value settling, and a coordinated-reset single-entry toggle mailbox refinement are now proved. Naively splitting elastic clocks has checked loss/duplication counterexamples.
- Further composed four-state contracts beyond the bound arithmetic/power, shifts, dynamic-index, mux, comparison, receiver-specific If, first-match/unique/no-default Case/CaseZ regions and checked symbolic CaseZ run schemas; resolve the retained backend differences before claiming universal value equivalence. Conditional written/reference cuts, scalar, fixed and nested count-parametric typed reset histories, independently clocked count-parametric register banks and a three-stage typed composition now have symbolic arbitrary-run bindings; further typed protocol/reference composition, mixed per-element modes and other variable-topology multiclock bindings and more general reference parameter-schema transformations than the current matching symbolic interface remain open.
- Net/tri-state resolution, derived clock generators, general derived reset logic, and physical multiclock behavior; unsupported translation must remain explicit rather than receive a proof certificate.
- The translator trust boundary: Lean proves generated models; independent simulator/RTL comparisons remain separate evidence, not a proof of the Dart-to-Lean translator.

Full FIR arithmetic/latency, complete example-specific protocols, and external
RTL semantics remain unproved but are not the current implementation priority.

### Component proof-status matrix

Here **symbolic** means quantified over the stated parameters, not every
possible use of a class. **Bound layout** means every data value (and state,
where applicable) of a checked structure, not every generator configuration.
The inventory test accounts for public `Module` descendants outside
examples; the following groups name all of them. Utilities built from these
classes are listed separately.

| Component classes | Current evidence | Remaining symbolic scope |
| --- | --- | --- |
| `NotGate`, `And2Gate`, `Or2Gate`, `Xor2Gate` | Symbolic-width two/four-state bit values and exact definedness regions, controlling-bit masking, no-Z and normalization laws; root/nested hardware bindings and independent raw X/Z replay | Further user-specific composed contracts; universal Dart generator/evaluator correctness |
| `AndUnary`, `OrUnary`, `XorUnary` | Symbolic two/four-state reduction/parity values and exact definedness/unknown regions, including empty-vector specifications and positive-width root/nested bindings; explicit-parameter XOR folds independent of seed width | Further composed generator contracts and universal generator/evaluator correctness |
| `Add`, `Subtract`, `Multiply`, `Divide`, `Modulo`, `Power` | Symbolic-width two-state arithmetic laws; bound four-state add/multiply definedness, exhaustive division/remainder regions and guarded power modular/zero/one laws | Remaining composed refinements and universal generator/evaluator correctness |
| `Equals`, `NotEquals`, `LessThan`, `LessThanOrEqual`, `GreaterThan`, `GreaterThanOrEqual` | Symbolic-width comparison laws; bound exact four-state equality/ordering definedness, X/value regions and equality simulator-agreement regions | Resolve ROHD's retained equality pessimism for universal backend value equivalence; remaining composed contracts |
| `LShift`, `RShift`, `ARShift` | Independent symbolic widths, exact retained-bit definedness, zero/in-range/overshift regions and values; dynamic and constant bindings with raw X/Z replay | Resolve ROHD's retained sign-Z arithmetic-fill difference for universal backend value equivalence; remaining composed contracts |
| `Mux`, `Passthrough` | Symbolic scalar widths; exact four-state mux full/per-bit definedness and shared-Z backend-agreement region; recursive typed-layout mux specification, bound symbolic-field layouts and whole-array families with symbolic dimensions | Resolve the retained shared-Z merge difference for universal backend value equivalence; indexed/per-element and remaining structured-layout/topology bindings |
| `IndexGate` | Symbolic two/four-state widths, exact selected-bit definedness, X exceptions and index-capacity parameter regions; scalar RTL corrected and replayed | Remaining generator/topology bindings and composed user contracts |
| `ArrayIndex` | Flattened, rank-two and arbitrary-rank per-axis typed selection with symbolic dimensions, field/index widths, exact unknown/out-of-range regions and root/nested backend replay | Further composed generator contracts and arbitrary heterogeneous schemas |
| `ArrayMap` | Shape-preserving uniform stateless kernels over symbolic counts/field widths; checked kernel hierarchy, fusion, transpose commutation and map/index/register transport regions | Heterogeneous or stateful kernels and arbitrary variable-field schemas |
| `BusSubset` | Symbolic forward/reversed bounds, bit-order/involution laws, and two/four-state hierarchical bindings | Remaining generator-region/topology bindings |
| `Concat`, `ReplicationOp` | Explicit dependent widths/counts and bit/value laws; dual-rail symbolic wiring bindings | Every structured layout and topology |
| `FlipFlop`, `Sequential` | Symbolic register regions and arbitrary runs; bound four-state sampled scalar histories with exact definedness and poison/hold/recovery laws; synchronous/asynchronous, high/low polarity, literal/constant-port/dynamic reset support; nested count-parametric typed layouts and independently clocked/reset count-parametric flop banks; fixed three-stage independent-clock typed composition with recovery and bounded settling; raw X/Z replay and recursive typed register codec/run specifications | Further typed protocol/reference composition, heterogeneous per-element modes and other variable-topology multiclock bindings; derived clock/general reset-expression timing, physical initialization and release safety |
| `Combinational` | Translation and behavioral proofs of bound conditional designs; arbitrary finite receiver-specific If-tree and first-match/unique/no-default Case/CaseZ poisoning, exact agreement/definedness and match-count regions; checked symbolic CaseZ run schemas, root/nested topology bindings and event-aware written/reference composition | Further composed bindings and universal generator correctness; latch semantics remain restricted |
| `TriStateBuffer`, `SimpleClockGenerator`, `ExternalSystemVerilogModule` | Explicit rejection, no semantic certificate | Resolution/derived clocks/external RTL; external RTL is deferred |
| `Always` | Abstract base, no independent implementation | Inherits obligations of concrete procedural blocks |
| `Swizzle` | Deprecated `Concat` alias | Same obligations as concatenation |
| `SynthArrayConcat`, `SynthArraySlice`, `SynthStructureConcat`, `SynthStructureSlice` | Backend wrappers accounted for via concatenation/slicing | Same symbolic structured-layout gaps as their underlying operations |

| Higher-level utility or example | Current evidence | Remaining scope |
| --- | --- | --- |
| `Pipeline` | Arbitrary-depth computation/latency and independent-stall specifications; symbolic-width arithmetic/run bindings; independent-clock stage specification and checked held-value settling through composed flops; arbitrary-depth four-state mixed-reset specification and bound three-stage typed composition | Stream/CDC protocols, variable-topology four-state bindings, all topology bindings |
| `ReadyValidPipeline` and elastic flop/gate compositions | Arbitrary-depth elastic FIFO safety/progress and symbolic response/depth deadlines for pure homogeneous or heterogeneous typed stage functions; symbolic-width identity/arithmetic and dependent-width two-slot bindings, actual transfer conservation, bounded waiting composition, and shared-clock synchronous/async recovery event deadlines; split-clock loss/duplication counterexamples | Stateful transformations, remaining heterogeneous topologies and typed/reset regions, safe multiclock transaction/CDC protocols, all topology bindings |
| Toggle mailbox (test-only composition) | Symbolic payload ownership/FIFO conservation, coordinated reset cancellation/recovery, actual-transfer bindings, clock-derived numerical delivery/source-capacity and composed round-trip deadlines across independent clocks | Unilateral reset/epochs, multi-entry FIFO protocols, physical CDC/reset-release safety |
| `FiniteStateMachine` | Bound encodings and selected arbitrary-run invariants | General state-count/encoding regions and per-design protocols |
| Typed structures/arrays/interfaces | Recursive typed schema codecs with arbitrary field counts/array dimensions, exact packed round trips and symbolic offsets; bound nested heterogeneous counts, general inverse-certified permutations, whole-array mux/flop families and independent clock/reset banks over symbolic counts/widths and arbitrary event histories; bounded generator-time reads, flattened/arbitrary-rank runtime selection, uniform stateless maps and rank-two transposes; map fusion, transpose commutation, exact map/index regions and arbitrary-history register transport with transformed resets, exact poison regions and reset-established correspondence | Heterogeneous/stateful maps, universal arbitrary variable-field-type generator binding, heterogeneous per-element reset modes and interface protocols |
| Addition trees and `MacUnit` | Symbolic payload-width properties listed above | All tree topologies and broader configuration regions |
| `Counter`, `OvenModule`, coefficient/filter examples | Bound configurations and selected compositional properties listed above | Fully symbolic configuration coverage; full FIR behavior deferred |

There is deliberately no “percent proved” derived from test counts. Completion
for a component requires its behavioral theorem, exact legal-domain/region
coverage proof, structural binding, and stated clock/reset/definedness model.

## Choosing the faster complete method

Use the existing `CompleteObligation` and `expectCompleteChecks` when the same
property can be established either by exhaustive enumeration or by Lean.
Selection uses measured enumeration and proof costs, including reuse of current
proofs. It chooses the expected cheaper complete route, not a guaranteed
wall-clock optimum.

The pilot also defines one finite domain consisting of **both** widths 1 and 2
and **every** operand pair: `2^2 + 2^4 = 20` cases. The enumeration checks all
four bitwise outputs on all 20 cases. The alternative symbolic theorem
establishes those same properties (and more). The test exercises enumeration on
a fresh small obligation and then explicitly requests its proof.
Another obligation covers all `2^400` operand pairs of a 200-bit adder;
the selector automatically chooses its all-width proof.

For an unbounded region, enumeration is not an alternative: certification
requires the general theorem and binding. A finite region is exhaustive only
when every configuration and its entire stated behavioral domain are included.
Random vectors, representative widths, and bounded traces must not be reported
as complete region coverage. Stateful properties additionally need a transition
invariant or complete reachable-state argument; enumerating inputs alone does
not cover arbitrary runs.

Rejected theorems must not be hidden by choosing enumeration instead.
`ROHD_PREFER_PROOF=1` checks deferred theorems even where enumeration is cheaper;
the proof-recording tool uses this mode. `requiresTheorem: true` is appropriate
when an obligation supplies a premise needed by another Lean proof.

Run the pilot and selector tests with:

```sh
ROHD_REQUIRE_LEAN=1 dart test test/formal/lean_parameter_space_test.dart test/formal/lean_complete_check_test.dart
```

Run all formal regression tests, including the composition and register-region
proofs, with:

```sh
ROHD_REQUIRE_LEAN=1 ROHD_LEAN_WORKERS=2 dart test test/formal --concurrency=2
```
