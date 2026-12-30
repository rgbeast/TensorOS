# Reproducing the Lean checks

Run the commands from the TensorOS repository root. The verifier needs
Python 3.10 or newer, Git, and a prepared installation of Lean and
Mathlib. The production comparison also needs GNU patch. It does not
require a copy of Mathlib in this project.

## Inputs

Set `LEAN_ENV` to a directory containing the following two entries.

* `toolchain/bin/lean` runs Lean **4.35.0**, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
* `mathlib4` is a built Git checkout at
  `56a005855ea17e0b0958f73ec801ae140b0a1679` with its built Git
  dependencies under `mathlib4/.lake/packages/`. The
  [manifest](../lake-manifest.json) specifies their revisions. The
  verifier checks the revisions and rejects tracked changes.

The paths in this layout may point to a shared installation.
`--lean-env` overrides `LEAN_ENV`. Set `TW` to a clean checkout of
[TensorWightman v1.0.0](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1)
at `29dc10e95a256338594ace80c7468d945cf5fea1`. An existing Git worktree
is sufficient. The library has a Lake configuration for use as a
dependency. The verifier uses the prepared installation directly and
does not run `lake update`.

## Commands

For the tensor library alone, with no network access or scalar imports,
compare the kernel replay with [core-checks.txt](core-checks.txt).

```sh
python3 -B verification/verify.py --tensor "$TW" --match
```

For the [scalar checks](../comparison/README.md), run either command.
The second includes all the results of the first and compares the full
report to [checks.txt](checks.txt).

```sh
python3 -B verification/verify.py --tensor "$TW" --resume --scalar comparator --fetch
python3 -B verification/verify.py --tensor "$TW" --resume --scalar production --fetch --match
```

For the separate [PC-141 application](../applications/README.md) set
`PC` to the root of [pc141-tensor v0.1.0](https://github.com/rgbeast/pc141-tensor/tree/0f2fcd39f77b20be953110fc6179cd248b6613f0).
The combined check compares against [combined-checks.txt](combined-checks.txt).

```sh
python3 -B verification/verify.py --tensor "$TW" --resume \
  --scalar production --fetch --pc141 "$PC" --match
```

The PC-141 source and configuration digest fixes the application inputs.
There are 610 main dependency modules and 11 observation modules.
The additional client is [PC141OS](../applications/PC141OS.lean).
The tensor library compiles with the same import paths with or without
these optional checks.

## Offline inputs and checkpoints

* `--fetch` allows downloads of missing scalar files only, from the
  pinned URLs in the two [manifests](../comparison/README.md).
  Each file must have the recorded SHA-256. Downloads are cached
  under `.build/verify/original/`. For offline use, supply
  `--sources "$MODULES"` with paths relative to module names, for example
  `Definitions.lean` and `GaussianField/SpectralTheorem.lean`.
  `--upstream "$OS"` can provide OSReconstruction files from the original
  `os-reconstruction/` package directory, including the comparator.
  The production run also needs the gaussian-field sources. Source order
  is `--sources`, `--upstream`, the download cache, then optional download.
  The [compatibility patch](../comparison/lean435.patch) applies only to
  a digest-checked scratch copy.
* `--plan` checks the input inventories without compiling them. It still
  prepares and validates scalar sources when requested. `--compile-only`
  finishes after the compilation and named axiom checks. Neither option
  produces a full verification report.
* Without `--resume`, all selected modules except explicitly reused
  dependencies are compiled again. `--resume` reuses matching **locally
  trusted** checkpoints. Keys include the installation, source and prior
  dependencies. Object digests and, for the local groups, log digests
  must match. The final replay always runs on a full check.
* `--reuse-tensor` reads the dependency's `.lake/verify/` checkpoints
  made with its own verifier. `--pc-cache "$CACHE"` reads an existing
  pc141-tensor `.build/` containing the `verify/` and `observations/`
  checkpoints. These options validate inputs and compiled parts, then
  use them read-only. These options require trusted local builds.
  For a fresh reproduction omit both options.
* `--save` records a successful check and `--match` requires an exact
  report match. Reports are available for the core library alone and for
  `--scalar production` with or without the PC-141 client. All three
  require kernel replay. The compiled artifacts, build logs and named axiom output
  (`.build/verify/axioms.txt`) stay in the ignored build tree. Reports
  contain no personal paths or timings.

## What is checked

1. [verify.py](verify.py) checks the release and manifest, the dependency
   helper's digest, TensorWightman's release fingerprint, the import
   graph and reachability of every library module from the imports-only
   [root](../TensorOS.lean). The tensor library sees only Mathlib,
   its dependencies and TensorWightman. Optional clients are compiled
   in separate groups.
2. Each compilation of local sources must be silent except for the
   requested named axiom reports. See [Checks.lean](Checks.lean),
   the individual comparison clients and
   [the application checks](../applications/Checks.lean). The verifier
   counts warnings in the external scalar sources separately. These
   include linter suggestions and deprecated names on stable Lean.
3. [Replay.lean](Replay.lean) reads public, server and private object parts
   where present. Each client module must contribute a theorem. Every
   client declaration is included, including private declarations and
   auxiliary lemmas. A client axiom or an unsafe or partial declaration
   is a failure. The imports-only root is a support module.
4. The verifier follows proofs and types to the required declarations
   from TensorWightman and optional external packages. It checks
   completeness against a fresh base of imported modules, rejects
   preloaded copies of declarations selected for replay and calls
   `Lean.Kernel.Environment.replay`. For the production specification
   it imports individual Mathlib modules into this base to avoid the
   expense of loading a blanket Mathlib import again.
5. It traverses the full dependency closure including the base. The only
   allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
   A theorem count refers to Lean theorem declarations, including
   generated lemmas. It is not a count of independent mathematical results.

This is an additional check by Lean's own kernel. It trusts Lean,
the prepared Mathlib environment and the local verification process.
It does not replay all of Mathlib or all unused upstream proofs. It
does not check the interpretation of the physics axioms or establish
mathematical priority.
