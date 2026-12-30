# Other reconstruction results near the checked chain

The [comparison](README.md) checks one multichannel theorem at a
specified revision. Other parts of the same repository also bear on
priority. In particular, [Boston's manuscript, §7.5](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/The%20mass%20gap%20of%20four-dimensional%20Yang-Mills%20theory%20from%20the%20Wilson%20lattice%20-%20Edwin%20Boston%20III%20-%202026-12-12.md#L24958-L25043)
discusses a scalar unitary result, flat tests and extraction of a gap
from time decay. The file name ends in 12 December, the text says
18 December and the pinned tree is from 25 December 2026. We use
the actual statements below. This part of the review compares source
texts. It adds no roots to the kernel replay. The accompanying
[hash list](../sources.tsv) identifies the principal documents.

## Four different density statements

| Where | What is dense | What is given |
|---|---|---|
| [Scalar unitary theorem](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/OSWightmanBoundaryAndLocality4D.lean#L5233-L5259) and [group law](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/OSGlobalPoincareGroupLaw4D.lean#L833-L873) | The span of the input vectors in an OS space | Density is a hypothesis, together with the vacuum and Gram formulas. It yields a unitary for scalar distributions. |
| [Mixed physical states](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelOSReconstruction4D.lean#L612-L631) | Mixed physical packets in their GNS space | Borchers positivity. This is the **source** of the isometry. |
| [Mixed Wick vectors](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L4621-L4659) | Phased Euclidean chains in the OS space | The multichannel OS hypothesis and unit-modulus phases. This is a family of **Euclidean** states. |
| [Mixed boundary states](GNSTotal.lean) in this comparison | The images of mixed physical packets in the OS space | A system with (R). Density of those images is a **conclusion**. |

The third row does not by itself prove the fourth. Euclidean chains
and Minkowski boundary vectors are defined by different operations.
The fourth is the missing range argument for
[the specified isometry](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10211-L10331).
It uses the vector tube, uniqueness of a zero trace and Wick point
limits. See [the detailed proof](GNS.md). The new result concerns the
native vector prescription. The assertion that a dense isometry
extends to a unitary is elementary.

Boston also has [strong continuity and local scalar field operators](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/ClayCompleteJaffeWittenTarget4D.lean#L2823-L2873)
for the richer `ClayCompleteYangMills4D` record. Distinguish these
assumptions from the bare multichannel system plus (R). Our joint
continuity result and two-way graph comparison use the latter system.
Comparison with the cyclic operator realization additionally needs
matching physical data. There is no priority claim for general
Poincaré continuity or the definition of an operator by concatenation.

## A distinct scalar formulation

[Lines 130–192 of the Wilson challenge](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment/blob/0507d38d206d678d1fb02133271697bf437178c9/YM4%20Lean/Challenge.lean#L130-L192)
and [190–252 of the corresponding Aperanton file](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/OutsideStatementOfTheContinuumLimitOfSU2AndItsLatticeMeasure4D.lean#L190-L252)
match line for line. We checked the former file's SHA-256 against
the attribution in the latter. It is
`ada446fc04ff7991bfaa0d52f71016c33dc003c92bb66d68c80c2cf1251bf9cb`.
The original repository also contains a [scalar reconstruction via a
bounded field form](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment/blob/0507d38d206d678d1fb02133271697bf437178c9/YM4%20Lean/Reconstruction/WightmanAssembly.lean#L232-L259)
including density, an isometry and assembly, with
[a Hermitian scalar target](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment/blob/0507d38d206d678d1fb02133271697bf437178c9/YM4%20Lean/Reconstruction/MinkowskiSpace/WightmanTheoryOfAEuclideanFieldForm.lean).
The challenge statement and this assembly serve different purposes.

* `WilsonOS.EuclideanAxioms` has joint flat tests, the Euclidean
  coordinate seminorm at order $kn$, factorial input, full $O(4)$,
  permutations, reflection reality and positivity on finite sequences.
  The time index is **3**. Its extra `Axioms.cluster` tests fixed
  spatial rays on positive-time pairs. Its domain of functions outside
  the flat subspace is unconstrained by the linearity and growth laws.
  The ordered packet convention and the uniform spatial limit of
  TensorOS should not be identified with these definitions by reduction.
* Boston's [flat density and uniqueness](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/TheOutsideLimitOnEveryFlatTestIsFixedByItsLatticeMoments4D.lean#L96-L141)
  use a span of products of real smooth functions with mutually
  disjoint compact supports. They imply agreement of scalar functionals
  on the whole flat subspace under the stated axioms. This is a direct
  precedent for determination via separated products. Those products
  may have overlapping time projections. The separate
  [TensorOS density statement](../../TensorOS/SlabDensity.lean) localizes
  to an ordered chamber with disjoint positive time projections. It
  gives a smaller positivity test on mixed words of different lengths.
* [GapAlongTimeAxis](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/TheGapOfTheOutsideLimitAlongItsOwnTimeAxis4D.lean#L183-L192)
  uses all nonnegative integer lags for real separated products in time
  slabs above height one. [The resulting OS gap and estimate on two
  different products](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/TheOsterwalderSchraderDatumOfTheOutsideLimitAndItsMassGap4D.lean#L698-L753)
  cost $\log 2/(64\ell)$ for $\ell>0$. The one-step inequalities
  of [SlabSpectrum](../../TensorOS/SlabSpectrum.lean) instead test ordered
  real chains at one arbitrary positive lag. The theorem is an
  equivalence with a sharp spectral condition, including the endpoint,
  for mixed data admitting a Wightman partner. [Moving tests](../../docs/Scan.md)
  use yet another quantifier and precision model.

Consequently the obstruction at $p>8$ in [the Gaussian
example](../../docs/Gaussian.md) concerns the **channel estimate in
the multichannel system**. Substituting `WilsonOS.EuclideanAxioms` into
that comparison would be wrong. In fact the scalar examples in the
paper satisfy the general factorial estimate for every $p$.

## A possible scalar interface

Here is an analytic check of one direction, independent of any lattice
existence claim. This is a proposed future Lean client, outside the
present formal comparison.

1. Given `WilsonOS.EuclideanAxioms`, permute coordinate 3 into the time
   slot. Restrict to Schwartz functions with all jets zero on partial
   diagonals. All coordinate derivatives there vanish. The positive
   order bound is a continuous Schwartz seminorm in each fixed
   dimension by evaluation of Fréchet derivatives on unit axes. Thus
   the functions restrict to continuous complex linear maps, and the
   coordinate bound is the OS II estimate with the same order. Apply
   full $O(4)$ to obtain the required proper rotations.
2. A finite list of strictly ordered packets can be summed by arity
   after inserting the complex coefficients. Each is flat outside
   the injective positive-time set. Reverse the reflected block by a
   permutation. The reflected products are flat including all cross
   coincidences, so linearity applies. The sequence inequality gives
   E2 including the empty word. This suffices for the scalar version
   of the basic quantitative theorem.
3. With the extra ray cluster axiom, use just one spatial unit ray on
   positive packets. Scalar spatial rotations act unitarily, preserve
   the vacuum and are strongly continuous by testing on compact packets.
   For a sequence of escaping displacements choose rotations taking
   that ray into their directions. A subsequence of the rotations
   converges. Replacing the two rotated vectors by their limits has
   a uniformly vanishing error by unitarity of translations. Density
   gives factorization for the limiting vectors on the fixed ray.
   Every subsequence has such a further subsequence. This yields the
   full spatial limit on packets, then on points. The simultaneous
   escape and sector argument in [Reverse](../../docs/Reverse.md)
   promotes it to E4 on the flat product domain.
4. A mixture satisfying only the first record need not have the ray
   property. One cannot silently apply step 3 to that mixture.

We did not include an equivalence of Wilson records, a reconstruction
of Wilson lattice limits or any verification of a Yang–Mills assertion
in this audit.
