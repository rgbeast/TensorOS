# TensorOS work log

[Preprint](paper.pdf) · [Proof index](paper/map.md) · [Verification](verification/README.md)

This retrospective log covers development and verification of TensorOS
v0.1.0 before the standalone repository was prepared. Grigory I. Rubtsov
is the author. OpenAI Codex assisted with the mathematical arguments,
Lean implementation, source comparisons, checking and writing.

## 29 December 2026 · From Euclidean data to Wightman distributions

The project began with the question of how to generalize the scalar
[OSReconstruction](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction)
theorems to mixed tensor fields in four dimensions. The first problems
were to obtain holomorphic continuation from Euclidean assumptions
and to derive the Lorentz law with component mixing. The proof uses
reflected states, [rational interpolation](docs/Newton.md) across time
gaps and a [weak boost equation](docs/TimeBoundary.md). It uses the
Wightman axioms and operator reconstruction from
[TensorWightman](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1).

The reverse construction gives the [full Wick pairing](docs/FullPairing.md)
on joint flat Schwartz tests. A [Laplace bound](docs/Laplace.md) describes
the range. The [Hilbert space comparison](docs/Hilbert.md) identifies
the packet completion with physical states. Separate Lean files check
the [scalar specialization](comparison/README.md) and the [conditional
mass-gap implication](applications/README.md).

## 29–30 December 2026 · Growth and comparison

The [internal review](audit/README.md) checked the distributional
conventions, the two continuation arguments and the scope of the
growth hypotheses. The proof of the [integer criterion](docs/Growth.md)
reduces the factorial estimate to boundedness of scores on finite
tables of increasing resolution. One finite set of species witnesses
failure through divergence of the scores.

The [literature review](audit/Literature.md) identified Edwin Boston III's
earlier multichannel reconstruction in Aperanton. A [separate check](audit/aperanton/README.md)
replayed a selected proof chain and then compared the [distributions](audit/aperanton/Equivalence.md)
and [operators](audit/aperanton/GNS.md) on common data. Products of
independent massless Gaussian fields give [sharp growth exponents](docs/Gaussian.md)
and distinguish the two sets of assumptions even with clustering.

## 30 December 2026 · Reproduction

The Lean 4.35.0 checks used a shared Mathlib installation. The
[core](verification/core-checks.txt), [scalar](verification/checks.txt)
and [combined](verification/combined-checks.txt) reports cover nested
sets of modules. The [Aperanton composition](audit/aperanton/checks.txt),
[dependency inventory](audit/aperanton/footprint.txt) and [joint comparison](audit/aperanton/comparison.txt)
record the additional checks. The comparison is limited to the listed
source selection. The application assumes a normalized stress tensor,
the charge law and a positive spin-two cut.

The [paper build](paper/README.md#build-and-check) generated the source
index and the verification table. The PDF check matched the bibliography
to every citing page and verified the links to the Lean declarations.
