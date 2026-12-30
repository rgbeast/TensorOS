# TensorOS

**Osterwalder-Schrader reconstruction for tensor fields in Lean 4.35.0**

[**Read the preprint**](paper.pdf) · [Guide by theorem](paper/README.md) ·
[Lean source index](paper/map.md) · [Build](#using-the-library) ·
[Verification](verification/README.md) · [Citation and licenses](#citation-and-licenses)

TensorOS reconstructs mixed Wightman distributions from Euclidean
Schwinger functions for Hermitian bosonic tensor fields in **3 + 1 dimensions**.
It proves the converse and identifies the physical Hilbert space.
For the quantitative form of OS reconstruction, the factorial growth
hypothesis of OS II is equivalent to a bound on a sequence of finite
tables. Each table uses only real Euclidean measurements.

**Grigory I. Rubtsov** · Institute for Nuclear Research of the Russian
Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673)

The project began as a generalization of the scalar reconstruction
theorems of [OSReconstruction](https://github.com/xiyin137/OSreconstruction).
That project covers every positive spatial dimension. TensorOS fixes
three spatial dimensions and allows arbitrary mixtures of species
and tensor ranks. For example, one correlation function can contain
two scalars, a vector and a rank-two tensor. A rotation mixes their
components, and reflection changes the sign of each time index. The
proof treats these operations and positivity together.

| Start with a question | Mathematical statement | Lean proof |
|---|---|---|
| Which Euclidean input suffices? | [Axioms and conventions](docs/Statement.md) | [Quantitative reconstruction](TensorOS/OriginalGrowth.lean#L107) |
| How can one test factorial growth? | [Finite tables at increasing resolution](docs/Growth.md) | [Bounded scores](TensorOS/GrowthScores.lean#L33) |
| Which Euclidean distributions occur? | [Exact range](docs/Laplace.md) | [Equivalence of the two hierarchies](TensorOS/LaplaceEquivalence.lean#L57) |
| How do the two state spaces correspond? | [Unitary identification](docs/Hilbert.md) | [Reflected and physical states](TensorOS/OSUnitary.lean#L43) |
| What changes compared with earlier formalizations? | [Scalar specialization](comparison/README.md) and [Aperanton](audit/aperanton/README.md) | [Scalar propositions](comparison/ScalarProduction.lean) and [multichannel comparison](audit/aperanton/GNSUnitary.lean#L114) |

## Main result

Start with continuous Euclidean distributions on Schwartz tests flat
to every order on the coincidence diagonals. Impose normalization,
translations, proper Euclidean rotations, reflection positivity with
one sign for each reflected time index, bosonic symmetry and spatial
clustering. The reflected form tests arbitrary finite sums of joint
packets. Both its off-diagonal entries and its mixed words matter.

* **Forward.** Under the OS II factorial bound of arity-linear differential
  order on each finite species set, [`tensor_os_original`](TensorOS/OriginalGrowth.lean#L107)
  gives a unique Wightman hierarchy with full Wick pairing and the
  quantitative OS II bound. No analytic continuation, spectral measure
  or Minkowski model is an input.
* **Factorial growth.** [A finite list at each resolution](docs/Growth.md)
  tests the growth hypothesis using only even-order real reflected
  readings. For each finite set of species the list gives one integer.
  These integers stay bounded exactly under the factorial estimate.
  A failure forces divergence on a fixed finite set. This result
  uses the basic Euclidean assumptions without clustering.
* **Reverse.** [`tensor_os_reverse`](TensorOS/Correspondence.lean#L40)
  constructs the unique paired Euclidean hierarchy from the Wightman
  axioms alone. It proves all of the Euclidean axioms above and
  reflection reality. There is no converse factorial bound in the statement.
* **Exact range.** [`tensorEquiv`](TensorOS/LaplaceEquivalence.lean#L57)
  gives a bijection between Wightman hierarchies and Euclidean data
  satisfying a test-function bound, `LaplaceBound`. The latter can be
  replaced by [a countable family of estimates per word](docs/Sampling.md).
  [`measurableTensorEquiv`](TensorOS/MeasurableEquivalence.lean#L71)
  is the corresponding measurable isomorphism for the evaluation
  sigma algebras.
* **Hilbert space.** [`Physical.comparison`](TensorOS/OSUnitary.lean#L43)
  identifies the reflected packet completion with the reconstructed
  Hilbert space. Positive time shifts give the physical heat semigroup,
  and spatial shifts give the unitary translations.
  [`tensorEquiv_operators`](TensorOS/LaplaceEquivalence.lean#L73)
  gives fields on the generated domain.

The full pairing includes absolute integrability against every flat
Schwartz test. This convention loses terms concentrated on coincidence
diagonals. The main result uses a union of rotated and permuted tube
charts covering all noncoincident Wick points. It makes no assertion
of extension to the entire complex Lorentz orbit of the permuted tube.

## Using the library

The [toolchain](lean-toolchain) fixes Lean 4.35.0. The [Lake manifest](lake-manifest.json)
pins [TensorWightman v1.0.0](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1)
and its Mathlib dependencies. From a clean checkout, run the following
commands in the repository root. The first command retrieves Mathlib's
precompiled files. A prepared shared installation can instead use the
[verification guide](verification/README.md).

```sh
lake exe cache get
lake build
lake env lean audit/Endpoints.lean
lake env lean audit/Conventions.lean
```

The first [example file](audit/Endpoints.lean) applies the theorems
through the public Lean interface. The [second](audit/Conventions.lean)
checks component order, reflection signs and Wick phases. Here is a
minimal example using [TensorOS.lean](TensorOS.lean).

```lean
module

import TensorOS

open TensorOS TensorWightman.QFT.ComponentData

variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {B : Kernels r}

example (e : Euclidean S) (g : OriginalGrowth S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B :=
  tensor_os_original e g

example (w : WightmanAxioms B) :
    ∃! S : Distributions r, FullBoundary S B ∧ Euclidean S ∧ Reality S :=
  tensor_os_reverse w

#check bounded_scores_iff
#check growth_failure_iff
#check tensor_os_levels
#check tensorEquiv
#check tensorEquiv_operators
#check sample_correspondence
#check gap_correspondence
```

For a local dependency in a second Lake project with the same toolchain,
place the two checkouts side by side. Add this entry to the second
project's `lakefile.toml` and run `lake update tensorOS` there.

```toml
[[require]]
name = "tensorOS"
path = "../TensorOS"
```

### Checking the proofs

The [verification guide](verification/README.md) gives an alternative
for a shared Lean and Mathlib installation, with a separate kernel
replay. The [core report](verification/core-checks.txt) covers 442
modules containing theorems and 4,428 theorem declarations, including
generated lemmas. The only axioms in the checked dependency closure
are `propext`, `Classical.choice` and `Quot.sound`.

The [scalar comparison](verification/checks.txt), [PC-141 application](verification/combined-checks.txt)
and [Aperanton checks](audit/aperanton/README.md#reproduction) have
separate entry points. They add no dependency to `import TensorOS`.
The [mathematical audit](audit/README.md) explains what each check
establishes and the [review guide](docs/Review.md) identifies further
questions. The [checksums](SHA256SUMS) cover the paper, proof index,
license texts and verification records.

## Two questions about the proof

**1. Can the holomorphic continuation be constructed from Euclidean
tensor data?** At fixed order, normalization, Euclidean covariance
and reflection positivity give the ordered density and holomorphic
dependence on all complex times with ordered real parts. Rotation of
time directions gives joint real analyticity. Symmetry extends the
density to all distinct Euclidean configurations. For a tempered
boundary we give both a sufficient quantitative estimate and exact
range criteria. The construction uses frequency localization, rational
interpolation of reflected packets and a recursion splitting the set
of complex time gaps. Read [Qualitative](docs/Qualitative.md),
[Localization](docs/LocalizationPlan.md), [Interpolation](docs/Newton.md)
and [Arity estimates](docs/Arity.md).

**2. How does Euclidean tensor covariance imply Lorentz covariance?**
First continue the weak infinitesimal rotation identity in a rescaling
parameter. The induced boost equation at the temporal boundary transports
the spectral half-space constraints to every frame. This yields cone
support and the full tube representative. Then continue a finite boost
orbit through imaginary rapidity to obtain the full tensor transformation
law, including component mixing. Overlapping rotation charts give
spacelike locality. Read [Time boundary](docs/TimeBoundary.md),
[Covariance and locality](docs/Approach.md) and
[Full Wick pairing](docs/FullPairing.md).

## Further results

| Question | Result |
|---|---|
| How is the inverse defined on the entire test space? | [Reverse construction, symmetry, clustering](docs/Reverse.md) |
| Can tempering be tested locally? | [Laplace restriction, open sets, determining tests and inversion](docs/Laplace.md) |
| Which reflected squares suffice? | [Exact per-word test and uniform real sufficient test](docs/Sampling.md) |
| How much data determine the hierarchy? | [Shrinking probes at one ordered configuration per arity](docs/Germs.md) |
| Are pointwise data sufficient? | [Equivalent point formulation and positive matrices](docs/Points.md) |
| Can one start with compact tests and real chains? | [Compact formulation and canonical projection](docs/Compact.md) |
| Can one use finite real rotational multiplets? | [Reduction to Cartesian tensors with a decoder](docs/Cartesian.md) |
| Which channel estimates are stronger than OS II growth? | [Sharp Gaussian examples](docs/Gaussian.md) |
| How do the packet maps and closed fields compare with Aperanton? | [Unitary comparison on all channels](audit/aperanton/GNS.md) |
| What follows before imposing clustering? | [Time semigroup, fixed space and decay](docs/Dynamics.md) |
| What happens to the reflected Hilbert space? | [Unitary identification and physical translations](docs/Hilbert.md) |
| What can be read from a single time step? | [Clustering, a sharp energy threshold and measurability](docs/Threshold.md) |

[Shrinking product probes and one comparison per lag](docs/Scan.md)
are further results on determination and spectral thresholds. These
use a different collection of observations from the growth criterion.

## Application to the physical mass gap

The [separate PC-141 client](applications/README.md) applies these results
to a stress tensor satisfying the published charge and symmetry
hypotheses. A positive spin-two cut at $\delta$ implies a physical
gap of at least $\delta/2$. The massive free example attains the
coefficient. This is conditional on physical input. Tensor rank alone
provides neither the stress normalization nor a positive cut. This
project does not construct Yang–Mills theory or settle
[PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141).

The [Euclidean implication](applications/PC141OS.lean#L57) uses the
[stress-to-gap theorem](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/PC141Tensor.lean#L40)
of [pc141-tensor](https://github.com/rgbeast/pc141-tensor).
[TensorWightman](https://github.com/rgbeast/TensorWightman) supplies
the [operator reconstruction](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/TensorReconstruction.lean#L114).

## Relation to earlier work

1. K. Osterwalder and R. Schrader,
   [Axioms for Euclidean Green's Functions](https://doi.org/10.1007/BF01645738),
   *Communications in Mathematical Physics* **31** (1973), 83–112.
   Section 6 discusses fields with spin.
2. K. Osterwalder and R. Schrader,
   [Axioms for Euclidean Green's Functions II](https://doi.org/10.1007/BF01608978),
   *Communications in Mathematical Physics* **42** (1975), 281–305.
   See the clarification on fields in §I, remark 5, the range problem
   in §III and the corrected growth hypothesis in §IV. The present
   [range criterion](docs/Laplace.md) uses explicit Schwartz seminorms.
3. [Osterwalder–Schrader Reconstruction in Lean](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/README.md)
   proves scalar distributional reconstruction for every positive
   spatial dimension. The [comparison](comparison/README.md) checks
   our specialization on its actual definitions at three spatial
   dimensions. The tensor proof uses its own continuation argument
   and does not import the scalar reconstruction theorems.
4. [TensorWightman v1.0.0](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1)
   provides the distributional Wightman axioms, spectral tube analysis,
   boundary and uniqueness results and operator reconstruction.
   This is the main proof dependency. See the [paper](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/paper.pdf) and
   [Physics Commons #12354](https://github.com/OpenRSI-Foundation/physics-commons/issues/12354).
5. [pc141-tensor v0.1.0](https://github.com/rgbeast/pc141-tensor/tree/0f2fcd39f77b20be953110fc6179cd248b6613f0)
   supplies the optional stress-to-gap theorem and the massive free
   model. See the [paper](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/paper.pdf) and [Physics Commons #13549](https://github.com/OpenRSI-Foundation/physics-commons/issues/13549).
6. [ym-spin-two](https://github.com/rgbeast/ym-spin-two) gives the
   [original spectral argument](https://github.com/rgbeast/ym-spin-two/blob/a6ab2a556c734757a9512c7fa75dfe73c84b50b1/proof.pdf)
   and a [reader's guide](https://github.com/rgbeast/ym-spin-two/blob/a6ab2a556c734757a9512c7fa75dfe73c84b50b1/guide.pdf)
   to the sharp factor of one half. See [Physics Commons #5218](https://github.com/OpenRSI-Foundation/physics-commons/issues/5218).
7. Edwin Boston III's [Aperanton](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/tree/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957)
   already constructs a multichannel tensor boundary and a GNS
   realization in Lean. The [comparison](audit/aperanton/README.md)
   checks a selected proof chain and identifies the two outputs on
   common inputs. The core proof imports no Aperanton declarations.

The classical theory already addresses fields with spin. The
[literature review](audit/Literature.md) distinguishes the antecedents
from the specific claims made in the [paper](paper/README.md). In
particular we make no claim to the first Lean tensor reconstruction.
See [NOTICE](NOTICE) for attribution and changes to upstream sources.

## Citation and licenses

Grigory I. Rubtsov (2026), [*Tensor Osterwalder–Schrader reconstruction
and a criterion for factorial growth*](paper.pdf), [TensorOS v0.1.0](https://github.com/rgbeast/TensorOS/releases/tag/v0.1.0).
Please cite the preprint and identify the software version used.
[CITATION.cff](CITATION.cff) contains both records. The [work log](log.md)
describes the development, the role of OpenAI Codex and the checks.

The code is available under [Apache-2.0](LICENSES/Apache-2.0.txt).
The preprint, documentation and reports are available under
[CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [LICENSE](LICENSE) for
the scope of each license and [NOTICE](NOTICE) for attribution.
