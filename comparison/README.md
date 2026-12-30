# Comparison with scalar OSReconstruction

TensorOS began as a tensor generalization of the scalar results in
[Osterwalder–Schrader Reconstruction in Lean](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/README.md),
revision `cf0904e34a7c146a9f312f601e3707dca4a87697`. It treats a scalar
field in every positive spatial dimension. Our specialization uses one
Hermitian field of rank zero and **three spatial dimensions**. The main
[TensorOS library](../TensorOS.lean) has no imports from OSReconstruction.
These optional clients compare mathematical propositions and reuse
upstream definitions and conversions. They do not import either of
the upstream reconstruction proofs.

## Exact statements

All names below are in `TensorOS.ScalarCheck`. The upstream
[comparator](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean)
is a self-contained audit specification over Mathlib. The
[production specification](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Specification.lean)
uses the actual OSReconstruction types. The original
[OSBridge](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/OSBridge.lean)
and [WightmanBridge](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/WightmanBridge.lean)
convert the underlying data and propositions.

| TensorOS theorem | Upstream type, at three spatial dimensions |
|---|---|
| [`scalar_comparator`](ScalarTheorem.lean) | `OSReconstructionAudit.EToR 3` |
| [`scalar_comparator_os_ii`](ScalarQuantitative.lean) | `OSReconstructionAudit.EToROSII 3` |
| [`scalar_production`](ScalarProduction.lean) | `OSReconstruction.EToRStatement 3` |
| [`scalar_production_os_ii`](ScalarProduction.lean) | `OSReconstruction.EToROSIIStatement 3` |
| [`scalar_production_reverse`](ScalarProduction.lean) | `OSReconstruction.RToEStatement 3 tensorSchwinger` |

The first forward problem asks for a Wightman family paired with the
given Euclidean data under a growth estimate of arity-linear order.
The OS II problem uses the original coordinate seminorms, a factorial
input bound and a quadratic-exponential output bound, with uniqueness
even among arbitrary families satisfying the pairing. The qualitative
result `scalar_production_unique` adds this same uniqueness conclusion.
`scalar_reconstruction` gives absolute integrability in the comparator
as well. No growth estimate is added to the reverse theorem.

## Why this requires proof

* In [ScalarInput](ScalarInput.lean) the flat test spaces agree by
  reduction, the parity and Wick factors are one and every polarization
  sum has just one term. The scalar growth record supplies normalization
  at length zero. Its bare OS record does not require it.
* In [ScalarReflection](ScalarReflection.lean) the scalar test product
  uses a different order for the reflected arguments. We permute the
  left block and use the upstream tensor relation on admissible products.
  [ScalarSequences](ScalarSequences.lean) collects repeated arities in
  finite packet sums before applying positivity of Borchers sequences.
  [ScalarReturning](ScalarReturning.lean) proves the reverse conversion.
* [ScalarQuantitative](ScalarQuantitative.lean) identifies the flattened
  coordinate jets, weights and suprema. It uses the tensor bound on
  the singleton set of species.
* On the Wightman side we use the
  [record comparison](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/comparison/OSComparison.lean)
  and [boundary comparison](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/comparison/OSBoundary.lean)
  of TensorWightman v1.0.0. These identify the distributional spectral
  axiom with the relevant scalar tube formulation and recognize the
  boundary values. The tensor theorem constructs the missing partner.
* [ScalarSamples](ScalarSamples.lean) proves `full_iff`. In this setting
  the upstream Wick relation between the given records and our stronger
  full pairing are equivalent. Uniqueness on the positive chamber,
  translation invariance and permutation symmetry determine the
  Euclidean functional, even though a general upstream witness is
  unconstrained at some points outside its tube.

[ScalarProduction](ScalarProduction.lean) also gives ways of replacing
the growth input. Given a scalar OS record, `scalar_production_samples_iff`
characterizes the existence of a paired Wightman record.
[ScalarGrowthTests](ScalarGrowthTests.lean) and the production
bridge give three equivalents of the **existence of the growth record**
`Nonempty (OSReconstruction.OSIIOriginalLinearGrowthCondition 3 S)`.

| Production theorem | Reading at order $2n$ |
|---|---|
| `scalar_production_diagonal_iff` | Eventually bounded real diagonal readings on a countable dense grid |
| `scalar_production_integer_iff` | Unit-resolution readings at all scales on that grid |
| `scalar_production_mesh_iff` | Capped integers on [finite rational meshes](../docs/Growth.md) at arbitrarily high levels |

Each condition explicitly includes normalization at zero and uses
the original zero-diagonal tests. `scalar_production_diagonal` gives
the quantitative OS II conclusion. [Sampling](../docs/Sampling.md)
explains how this growth test differs from the per-word range test.

## Two reverse targets

The production proposition takes a reconstruction function as an
argument. Our `tensorSchwinger` integrates the noncoincident Euclidean
values of [the tensor construction](../docs/Reverse.md). We prove

```lean
OSReconstruction.RToEStatement 3 R ↔ R = tensorSchwinger
```

for any such function `R`. Thus any other constructor proved to have
this property agrees on the entire upstream flat test space.

The comparator instead fixes `constructSchwinger` by choosing an
extension to the full **permuted extended tube** (PET) under the complex
proper Lorentz group, allowing a common complex translation. Its
total definition includes fallback values. In
[ScalarReverse](ScalarReverse.lean), `fixed_reverse_iff` proves exactly

```lean
OSReconstructionAudit.RToE 3 ↔
  ∀ Z : OSReconstructionAudit.Wightman 3,
    OSReconstructionAudit.constructSchwinger Z = schwinger Z
```

The equality on the right is **open in this independent development**.
Our rotated and permuted charts cover every noncoincident Wick point.
That suffices for the integrals. It does not by itself prove the existence
or translation independence of the comparator's chosen extension to the
entire PET. This project does not claim a second proof of the fixed
comparator reverse statement.

## Source boundary and compatibility

Use [the verifier](../verification/README.md) with `--scalar comparator`
or `--scalar production`. The smaller check needs only `Definitions.lean`
from OSReconstruction. The production check reads 39 source entries from
the [dependency manifest](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/comparison/sources.tsv)
and 15 more from [sources.tsv](sources.tsv), including the two bridges
across the combined manifests. The 54 entries comprise 31 files from
OSReconstruction and 23 from
[gaussian-field](https://github.com/mrdouglasny/gaussian-field/tree/e28a381288f0c6cdd275f9fd84cfb1b20feea957).
They are dependencies of the interface check. The file count is not a
count of imported reconstruction arguments.

The upstream [toolchain](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/lean-toolchain) is Lean
4.35.0-rc4. TensorOS and TensorWightman use stable Lean 4.35.0. The
verifier checks each original SHA-256, then applies
[three compatibility edits](lean435.patch) to a private build copy of
[Core.lean](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/Reconstruction/Core.lean).
A zero-membership proof uses the existing submodule property and two
calls of `contDiff_apply_apply` drop an obsolete argument. The patched
digest is checked too. The edits change no statement or definition.
The specification, comparator definitions and bridges retain their original
bytes. No upstream checkout is modified. The production comparison
concerns these interfaces on stable Lean, without a rebuild of the
entire external library.
