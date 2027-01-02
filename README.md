# kefir

**K**ernel **E**nforcing **F**ormal **I**nference **R**ules: an independent
external proof checker for Lean 4.

kefir checks Lean developments without trusting Lean's own kernel, and aims to do
it with as little memory and as few instructions as possible. It reads
declarations exported by [lean4export](https://github.com/leanprover/lean4export)
(formats 3.1.0 and 3.2.0) and checks every type and proof itself, including inductive types
and their recursors, which it re-derives rather than taking from the export.

For large files, kefir checks independent proofs in parallel and shares
checked types, reductions and successful comparisons within each worker.
When the value graph cannot finish a proof, the ordinary checker can retry it.
The parallel checker and evaluator
build on [Alexey Ivanov’s work](https://github.com/SaveTheRbtz/kefir/tree/codex/arena-minute).

## Proof checks

kefir accepted all 56 archived [Alpöge–Anonymous–Claude solution exports](https://math.mit.edu/~drew/alpoge-anon-claude/)
and the [Beal solution export](https://math.mit.edu/~drew/beal/).
All 57 reports listed only `propext`, `Quot.sound` and `Classical.choice`.

kefir accepted all 1,044,230 declarations in the
[Fermat’s Last Theorem solution export](https://math.mit.edu/~drew/flt/)
with the same three axioms.

Acceptance is relative to the axioms the report lists. It does not establish that
a theorem states the intended claim or that its assumptions are justified.

## Benchmarks

### Fermat’s Last Theorem

An earlier native PGO build checked the 37.76 GB export on an eight-vCPU
AMD EPYC 7643 Linux VM once per thread count with the default 16 GiB
managed memory limit. Wall time includes reading the compressed filesystem.

| Proof threads | Wall time | User instructions | Peak RSS |
| ---: | ---: | ---: | ---: |
| 4 | 35m 14s | 13.41 T | 13.24 GiB |
| 8 | 28m 23s | 13.62 T | 13.41 GiB |

On an Apple M1 Max, the native PGO candidate checked the same export
once per thread count while Lean compilation occupied about three cores.
Both runs accepted all 1,044,230 declarations.

| Proof threads | Wall time | Instructions retired | Peak RSS |
| ---: | ---: | ---: | ---: |
| 4 | 12m 37s | 11.64 T | 15.70 GiB |
| 8 | 11m 11s | 11.61 T | 14.18 GiB |

## What it does differently

kefir checks the same type theory as Lean's kernel and aims to accept and
reject the same declarations. The differences are in what it trusts, what its
answers mean, and how it computes.

### What it trusts

- **Recursors are rebuilt, not read.** Lean's kernel generates an inductive
  type's recursor and computation rules itself; an export contains them as
  data. kefir generates them from the inductive declaration, then requires the
  exported recursor type, every computation rule, the parameter, index, motive
  and minor-premise counts and the K-like flag to match what it generated. A
  mismatch rejects: an export whose rule for `PUnit.unit` returns the wrong
  term is rejected even though every declaration in it is well typed.
- **Declarations must be closed.** A declaration type or body, inductive type
  or constructor type that contains a bound variable no binder binds, or a
  universe parameter the declaration does not list, is rejected. The first
  check reads a summary kefir records on every term as it builds it, so it
  costs one lookup per declaration; the second is one walk over the term.
- **Native arithmetic is earned.** Nat and String literals are computed
  natively only after the prelude definitions they stand for have been checked
  and found to have their expected form.
- **Native-computation axioms are refused by default.** Reaching an axiom
  with a `_native` name component ends the run in decline unless the run allows
  all declared axioms (see [Axiom policy](#axiom-policy)).

### What its answers mean

- **Decline is a verdict of its own.** An unsupported construct, an exhausted
  work or storage budget, or a computation kefir abandons ends in decline, never
  in reject. Budgets are charged the same way in every build, so a given input
  always gets the same verdict.
- **Rejections come from named rules.** Failing to show two terms equal proves
  nothing. kefir rejects only when a specific rule establishes a difference:
  two universes that compare unequal, a Sort against a function type, two
  distinct constructors, two different axioms or local variables in head
  position, a wrong exported recursor, a duplicate name. A comparison that
  fails in any other way declines.
- **Equalities are not chained.** Lean's kernel joins proven equalities into
  classes, so a = b and b = c answer a = c without a check. kefir compares a
  and c itself, because chaining makes an incomplete procedure's answers
  depend on the order of comparisons.

### How it computes

- **An evaluator does most of the work.** Instead of substituting arguments
  into terms, kefir evaluates a term together with an environment of values,
  unfolds a definition only when its value is needed, and reuses the result of
  evaluating the same term in the same environment. This evaluator only ever
  confirms; when it cannot finish, the declaration is re-checked by a separate
  substitution-based checker, which can also reject.
- **Variables under binders are reused.** Going under a binder, the evaluator
  names the new variable by its type and binder depth, so the same binder met
  again can reuse earlier work. The variable stays reserved until the checker
  finishes reducing the inferred type of the body.
- **Proof arguments are not compared.** When two applications of the same
  function are compared, an argument whose type is a proposition is skipped,
  since any two proofs of a proposition are equal. Which arguments are proofs
  is read once from the function's type and cached.
- **Structures are split before they are reduced.** A recursor applied to a
  value of a single-constructor structure can fire on that value's projections
  without first reducing the value.
- **Hot definitions get derived rules.** When one definition has been unfolded
  32 times while checking a declaration, kefir derives rules from its body of
  the form "if these arguments are these constructors, the call is this field,
  this argument or this recursive call", and applies them instead of unfolding
  while they match. Nothing is keyed by name.
- **Decoding and checking overlap.** On large native exports, proof workers can
  check earlier declarations while the reader decodes later ones. Each
  proof sees only the declarations available at its original position.
- **Caches are small and forgetful.** Most caches are fixed-size tables of at
  most 2¹⁹ slots that overwrite on collision, so a large input pays memory only
  where kefir must remember exactly. Every cache states which results it holds
  and where they remain valid.
- **Input streams through.** Each declaration is checked as soon as its record
  is read, and the working storage for checking it is released afterwards.
  The export's text is never held whole; each decoded expression is kept as
  one compact 16-byte row for the rest of the run.

## Build and run

Input is lean4export NDJSON, formats 3.1.0 and 3.2.0. Requires Rust 1.100.1 or newer. Under
rustup, `rust-toolchain.toml` selects 1.100.1, the version kefir is tested and measured
with; the JSON report's build identity records the compiler actually used. Then:

```sh
cargo build --release --locked
./target/release/kefir check path/to/export.ndjson
```

For a build tuned to the machine it runs on, use
`RUSTFLAGS="-C target-cpu=native" cargo build --release --locked`.
The ordinary build above remains the reference build.

The Lean Kernel Arena's native entry uses a profile-guided build instead:

```sh
nix develop -c sh scripts/pgo.sh
```

`flake.nix` supplies the compiler named in `rust-toolchain.toml`.
`scripts/pgo.sh` checks the committed exports listed in `pgo/inputs.sha256`
with an instrumented build, then rebuilds `target/release/kefir` with the
merged profile. Both passes use O3 and fat link-time optimization. The
training inputs are kefir's Init.Prelude and wide-arithmetic exports. The
build fails unless both are accepted. Outside Nix the script needs the
pinned toolchain with its `llvm-tools` component.

On 64-bit Windows, install Rust with the MSVC toolchain and the Visual
Studio C++ build tools. Run these commands from PowerShell in the checkout.

```powershell
cargo build --release --locked
.\target\release\kefir.exe check C:\proofs\export.ndjson
```

For one file, the `check` command is optional. Options can precede or follow the path.
An explicit path takes precedence over `IN`. The JSON report goes to stdout.
With `kefir` on your PATH, either of these commands works.

```sh
kefir check path/to/export.ndjson --proof-threads=4
kefir --proof-threads=4 path/to/export.ndjson
```

To check several independent exports, run `kefir check a.ndjson b.ndjson`.
Each file gets its own limits. Kefir prints one JSON report per file in
argument order and returns the highest individual exit code.
Up to four small files (under 8 MiB) can run together within the
thread limit. This can raise peak memory. Use `--low-memory`,
`--max-checker-memory` or `--proof-threads=1` to process one file
at a time.

Use `--` before a filename beginning with a dash or named `check`.
For Lean's `lake comparator`, add this entry to the challenge configuration
using the absolute path to the installed executable.

```json
{ "external_kernels": { "kefir": ["/path/to/kefir", "check"] } }
```

Comparator appends the solution export and requires exit 0. Kefir retains
its default axiom policy and Comparator checks the permitted axiom list.

Kefir does not elaborate Lean source or run tactics. The same checker is available
in process through `Run::new(false).check(reader, writer)`.

| Exit | Outcome |
| --- | --- |
| 0 | Accept: the complete supported input checked successfully |
| 1 | Reject: an implemented check established invalidity |
| 2 | Decline: support, policy or resource limits prevented accepting or rejecting |
| 3 | Input error or internal failure, distinguished by the report's diagnostic code |

### Proof threads

For native regular files of at least 8 MiB, kefir uses the CPU allowance
available to the process to size its proof-checking team. To limit the
team, pass a positive decimal count. Use one for serial checking.

```sh
IN=path/to/export.ndjson ./target/release/kefir --proof-threads=8
```

The limit applies to proof workers. Decoding and coordination run
separately. Actual concurrency depends on CPU availability and pending
proofs. Fewer than 2,048 queued proofs use one worker. A larger team
splits the remaining resource budget more ways and can trigger serial
replay. Use a smaller limit to leave CPUs available for other work or
to give each worker more of the shared budget.

The library uses automatic sizing with `Run::check_file` and accepts
an explicit limit with `Run::check_file_parallel`. The streaming
`Run::check` entry point stays serial.

WASI builds check proofs serially.

### Axiom policy

By default, kefir excludes axioms whose names contain an exact `_native`
component. To admit all declared axioms explicitly:

```sh
IN=path/to/export.ndjson ./target/release/kefir \
  --axiom-policy=allow-all-declared-axioms
```

Admitted axioms still have their types checked and appear in the acceptance
report, including `sorryAx`. This option does not verify native computations.
Keep the selected policy with the command or run configuration; the report alone
does not identify the policy.

### WebAssembly

kefir also builds for `wasm32-wasip1` and runs under Node.js's WASI on one thread.
It uses the low-memory policy and can report different storage and work
charges from a parallel native run. It needs the target's
standard library and Node.js 24 (tested with 24.16):

```sh
rustup target add wasm32-wasip1
scripts/wasm/build.sh
node scripts/wasm/run-wasm.mjs target/wasm32-wasip1/release/kefir.wasm \
  path/to/export.ndjson --axiom-policy=allow-all-declared-axioms
```

The runner takes the export as an argument instead of `IN` and passes kefir's exit
code through. A trap, an engine-stack overflow or any other host failure exits 3,
never a verdict. The wasm build can address at most 4 GiB of memory. An input
that needs more ends with an internal failure (exit 3), never a verdict.

The optional CLI flag `--reject-malformed-literals` supports Arena scoring
on native and WASM. A confirmed malformed Unicode string (including a name
component) or byte array in a format 3.2.0 record of at most 4096 bytes
exits 1 while retaining the `input_error` report. Without the flag it exits
3. Other input errors and internal failures still exit 3.

## Resource limits

Native checking streams the input by default. When the budget permits,
each proof worker can retain up to 64 MiB of checked state across
declarations, or up to 192 MiB after the reader has admitted at least
1 GiB of input. Use
`--low-memory` to keep the smaller cache policy. On Linux this also
enables a pre-scan for regular files of at least 640 MiB so checked
proof pages can be released. This trades extra work for lower peak RSS.

`--max-checker-memory=SIZE` limits managed storage, including worker
caches and report buffers. It excludes pre-scan scratch, stacks and
allocator overhead. It does not cap process RSS. Use bytes or
a binary suffix such as `512M` or `8G` (uppercase K, M, G, T).
The minimum is 2 MiB. The maximum and default are 16 GiB on native
builds and 4 GiB on WASI, which always uses the smaller cache policy.
An invalid size is an input error. A check that exhausts its budget
declines. The resource profile identifies the mode and limit.


- **Stack:** Native checking reserves 2 GiB of virtual address space for the
  checking thread and for each proof worker. Physical memory use depends on
  recursion depth. The evaluator tracks its own stack use and
  gives up an attempt before the end of the reservation.
- **Storage:** up to 16 GiB of managed live storage, plus fixed limits on input size,
  record size, nesting depth and charged work.

Overflow checks stay enabled in release builds.

## License

Licensed under the Apache License, Version 2.0. See LICENSE. Third-party notices do not specify the license of kefir itself.
