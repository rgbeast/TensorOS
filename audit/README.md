# Mathematical review and reproducibility checks

**29–30 December 2026.** We restated the assumptions from the Lean
declarations, derived the analytic and covariance arguments separately,
tested the conventions with independent examples and rebuilt the proofs
in isolation with a shared Lean and Mathlib installation. The review
led to additional proofs and an explicit comparison with Aperanton.
The [preprint](../paper.pdf) describes these results. This internal
review has not undergone external peer review.

## What the evidence supports

| Claim | Check | Limitation |
|---|---|---|
| The tensor signs, rotations and spectral variables agree with the stated conventions | [Contract](Contract.md) and [explicit components](Conventions.lean) | Four spacetime dimensions, Hermitian bosonic fields and the specified tensor powers |
| The proof constructs a holomorphic continuation and recovers Lorentz mixing | [Analytic and covariance arguments](Arguments.md) | A tempered boundary requires additional control. Local Wick charts cover distinct Euclidean points. |
| A condition on real packet measurements characterizes the OS II input bound | [Finite tables and error bounds](../docs/Growth.md) | All resolutions are needed. This is a separate question from membership in the [exact range](../docs/Laplace.md). |
| Boston has earlier multichannel reconstruction proofs in Lean | [Public record and proof chain](aperanton/README.md) | A selected, hash-checked source projection with modified imports. No assessment of the Yang–Mills claims. |
| The two constructions agree on common data | [Comparison of distributions](aperanton/Equivalence.md) and [GNS comparison](aperanton/GNS.md) | The time-reflection identity matters. For bare input the physical comparison is with the projected data. |
| The hypotheses can be separated even with clustering | [Sharp Gaussian exponents](../docs/Gaussian.md) and [cost of representing a physical distribution](aperanton/Lift.md#arbitrary-finite-combinations-of-physical-words) | The obstruction uses the channel estimate with exponent two on the factorial. Other estimates can admit more examples. |
| The tensor result specializes to independent scalar statement types | [Production client](Production.lean) and [specification comparison](../comparison/README.md) | Three spatial dimensions. Equality with a fixed constructor using the full permuted extended tube remains a separate question. |
| A spin-two threshold can bound a mass gap in the application | [Free example](Application.lean) and [hypotheses](../applications/README.md) | Conditional on stress and charge data and the cut. No existence or gap proof for Yang–Mills. |

The [literature search](Literature.md) and [further comparisons](PriorArt.md)
give the reasons to avoid a broad priority claim. The most specific
contributions are the joint arguments with their stated uniformity,
the characterization by reflected packets, the sharp examples and the
comparison theorems. The [nearby scalar results](aperanton/Neighbors.md)
further limit which conclusions can be attributed to this work.

## Reproduce the checks

1. Set `LEAN_ENV`, `TW` and optionally `PC` as in
   [verification](../verification/README.md). Start with its core
   check, then run the production and combined checks when desired.
   The reports record input digests, module counts, named axiom
   checks and kernel replay.
2. Compile [Conventions](Conventions.lean) and
   [Endpoints](Endpoints.lean) in separate processes after building
   the core. Add the optional application and scalar clients only
   after the combined build.

```sh
python3 -B audit/check_clients.py
python3 -B audit/check_clients.py --scalar --application
```

   The immediate checks expect a fresh build in the default layout.
   With `--reuse-tensor` add `--tensor-cache "$TW/.lake/verify"`.
   With an external PC-141 build pass the same `--pc-cache` as in
   the main verifier. These four clients must be silent. Their example
   declarations are outside the replay totals for the library.

3. See [the independent Aperanton check](aperanton/README.md#reproduction).
   It first checks the external chain with no TensorOS library present.
   A [wider replay](aperanton/README.md#which-proofs-use-the-missing-files)
   checks every safe declaration in the selected source. The final
   comparison uses both libraries. Their proof counts overlap and
   should be reported separately.
4. Rebuild the [PDF and line index](../paper/README.md#build-and-check).
   Verify that each reference leads to the statement intended in the
   paper. Matching line numbers alone cannot check the mathematical
   meaning of the reference.

To refresh the public software sources used for the literature
comparison, run `python3 -B audit/check_sources.py` with network
access. It reads 25 pinned texts and compares their SHA-256 digests
with [sources.tsv](sources.tsv). It never runs the downloaded files.
[queries.tsv](queries.tsv) records repository and issue searches.
The records of public pushes have a shorter lifetime than the source
permalinks. See the [evidence and caveats](aperanton/README.md#dates-of-pushes-and-public-evidence).

For a guide to checking the mathematical assumptions and the scope of
each implication, see [Reading the proof](../docs/Review.md).
