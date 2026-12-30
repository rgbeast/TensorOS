# Comparing the additional results

The [main review](Literature.md) covers reconstruction and the packet
criterion for OS II. This supplement records the closer comparisons for
the additional results as of **30 December 2026**. The links below give
the statements we compared. A statement here that a feature was not
located is limited to this search. Neither independent verification by a
third party nor a claim of world priority is implied.

## Extension from separated tests

The paper of Bhattacharjee, Bhattacharya, Lockwood and Romanov,
[One Cube Estimate Implies the Yang–Mills Mass Gap, v7](https://hexagonmath.org/2610.00341v7)
is particularly relevant. This is a Hexagon identifier. The numerical
identifier there has a different meaning on arXiv. We cite the argument as a public precedent. We have not assessed the
underlying Yang–Mills proposal.

* [Condition (Gs)](https://hexagonmath.org/pdf/2610.00341v7#page=161)
  bounds separated products in a cube of side $L$ by
  $K^n(n!)^\beta(1+L)^{qn}\delta^{-pn}\prod\|f_j\|_\infty$,
  eventually in the approximating sequence for each $n,L,\delta$ and
  cube. Lemmas 297–298 and
  [Theorem 299](https://hexagonmath.org/pdf/2610.00341v7#page=162)
  extend limits to flat joint tests, with seminorm order linear in
  $n$ under (Gs), and pass positivity and the semigroup law to them.
  The source uses its hypotheses on the limits and their origin.
* [CompactOS](../docs/Compact.md) starts with algebraic linear maps on
  arbitrary **joint** compact tests away from the diagonals. Its bound
  uses $\int |f|$, an exponent linear in $n$ on the ratio of radius
  and separation and a factorial type constant. A test supported in a
  product of cubes satisfies $\int|\prod f_j|\le L^{4n}\prod\|f_j\|_\infty$.
  Converting the sup bound on products back into a joint integral
  bound requires an argument. We have not identified the two hypotheses.
  Our equivalence with OS II uses the rest of the basic tensor axioms in
  the direction *from* flat estimates. It includes a separate proof
  that positivity need only be checked on finite sums of real chains
  with complex coefficients. This work credits the earlier extension
  mechanism and the [other precedents](Literature.md#two-quantitative-questions).
* The exact statement about the finite integer tables in
  [Growth](../docs/Growth.md) has a different quantifier. They consist
  of selected **squares** at prescribed meshes, with a cap on each
  reading. They test growth once all the basic axioms hold. They
  cannot replace the symmetry, positivity or existence requirements.

## Reflection and representations

Jaffe and Janssens,
[Reflection Positive Doubles, Proposition II.8](https://arxiv.org/pdf/1607.07126#page=9)
and [Proposition II.11](https://arxiv.org/pdf/1607.07126#page=10),
give the equivalence of hermiticity and reflection invariance for a
continuous neutral functional on a double, and obtain reflection
invariance by polarization from full reflection positivity. An adjoint
average is elementary for a sesquilinear form. TensorOS uses the
reflection of the **joint compact functionals**, extends positivity
from real slab chains and proves that this average is the unique
positive hierarchy with the specified vacuum interference readings.
It proves this for growth-controlled data on the off-diagonal domain.
One must supply a density or determination argument to pass from the
Hermitian form back to a hierarchy. See [the proof](../docs/Compact.md)
and the [counterexample and projection in actual Aperanton types](aperanton/Lift.md).

For the reduction of rotational multiplets compare Sophie Morel's
[MAT 449 notes, Exercises IV.9.3–4](https://morel.perso.math.cnrs.fr/notes_449.pdf#page=224).
For a compact Lie group see the proof in the Instituto Superior
Técnico [lecture notes, Corollary 20.3(ii)](https://fenix.tecnico.ulisboa.pt/downloadFile/563568428775317/notes.pdf#page=111).
Tensor products of a faithful finite-dimensional representation and
its dual contain all irreducibles. Their matrix coefficients separate
points, and orthogonality rules out any omitted irreducible once
density is known. The orthogonal vector representation is self-dual. [Cartesian](../docs/Cartesian.md)
uses the same principle in a real form, directly through Haar integration
and polynomial density. The Lean argument supplies finite expansions
of the columns, a parity intertwiner and a decoder compatible with
word estimates and reflection. The general representation-theoretic
principle has long been known. The checked transport of the whole OS
problem, including infinite sets of finite multiplets, is the useful
contribution here.

## Gaussian examples

The pair sum is the classical centered Gaussian moment formula
[of Isserlis](https://doi.org/10.1093/biomet/12.1-2.134). A power $p$ of
this entire sum corresponds off the diagonals to taking an independent
copy in each of $p$ factors at every insertion. It differs in general
from a Wick power of a single field. We work with the explicit functions
on configurations of distinct points. No path measure, products of
singular distributions on the diagonals, or renormalized composite
fields are constructed in this example.

* For positivity of the reflected kernel $|x|^{-2}$ in dimension four,
  compare Neeb and Ólafsson,
  [Proposition 6.1](https://arxiv.org/pdf/1206.2039v2#page=36).
  Their result covers all exponents in its stated range. The present
  proof evaluates a Gaussian integral on two complex coordinates.
* For Gaussian reflection positivity compare Jaffe, Jäkel and
  Martinez, [Proposition III.3](https://arxiv.org/pdf/1201.6003v2#page=12).
  For formal work see Douglas, Hoback, Mei and Nissim,
  [Formalization of QFT](https://arxiv.org/pdf/2603.15770#page=30),
  on the Schur product argument. The Lean files here pass from
  positivity of a cross matrix to mixed point moments by finite
  differences of exponentials. This avoids assuming finite diagonal
  variances for point values.
* The row sum bound for positive matching weights follows by expanding
  at one vertex. The geometric input is packing in four dimensions.
  The converse uses a box of side proportional to $n^{1/4}$ and a
  separate two-site test. The [combined result](../docs/Gaussian.md)
  is an exact pair of exponents. The necessary and sufficient costs
  are $p/4$ on $n!$ and $p$ on inverse separation per insertion, up
  to an exponential in $n$ and with the large-separation cutoff in that
  statement. The number eight comes from setting the first cost to
  two. It depends on the precise comparison bound. It is **not** a
  critical dimension or an upper limit on reconstructible fields.

This last result separates two quantitative hypotheses **with both
cluster properties**. The 4D examples of order $p>8$ meet the OS II
estimate, have a unique Wightman partner and cannot be recovered by
any fixed finite linear combination of channels satisfying Boston's
per-channel estimate. See [Exclusion](aperanton/Exclusion.lean).
For the corresponding physical distributions a [stronger result](aperanton/ArityCost.lean)
even allows different systems at each order. The
[weighted cost](aperanton/Lift.md#arbitrary-finite-combinations-of-physical-words)
of an exact finite representation must exceed every exponential along
a sequence of orders. This comparison leaves open limits, changes of
unbounded cost and other theorems in that project. The non-clustered examples of
[finite-order agreement](../TensorOS/MomentSeparation.lean) answer a
different question about OS II itself.

## Analytic vectors and recovering a threshold

* Neeb, [Theorem 5.1](https://www.numdam.org/item/10.5802/aif.2660.pdf#page=21),
  proves a more general Gram analyticity theorem, even for analytic
  Fréchet manifolds. The [Lean proof](../TensorOS/GramRegularity.lean)
  only needs finite dimensional real parameters. It factors a local
  Taylor kernel through a Hilbert space of ordered monomials.
* Hoole, Jaffe and Jäkel,
  [Quantization Domains, Theorem 2](https://arxiv.org/pdf/1304.6138v2#page=6),
  discuss the Euclidean analogue of Reeh–Schlieder, using analytic
  continuation of vectors. Their development includes field and
  energy assumptions. Our local statement uses the basic tensor
  hypotheses, arbitrary neighborhoods of one ordered configuration
  at each length, and a proof of totality for a prescribed thinning
  of a shrinking family of **product** probes.
* For fixed heat vectors compare Keller, Lenz, Vogt and Wojciechowski,
  [Theorem 1.1](https://arxiv.org/pdf/1101.0373v2#page=3). It identifies
  the strong ground-state limit and the exponential rate of a diagonal
  matrix coefficient by spectral calculus. In our problem the vector
  changes with the lag. A leading Taylor coefficient in the quotient
  by a closed rate subspace cannot stay invisible along the specified
  infinite subsequences. Log convexity and the Gram argument give the
  required uniformity. We recover the threshold including its endpoint
  in a single prescribed ordering of tests. See
  [the scan](../docs/Scan.md).
* Countable coding and the measurability of a supremum over rational
  levels use elementary facts. The part worth singling out is a
  theorem about **which measurements work**, with one comparison of
  a centered quantity per lag and an explicit ambiguity band.
  These are continuum data, with exponential accuracy at a positive
  trial value. There is no error bound for a finite truncation,
  experimental protocol or statistical estimator. The code determining
  a whole hierarchy from vacuum readings has different inputs.

## Assessment and search limits

We checked the referenced propositions, their domains and the inputs
to their proofs. The follow-up searches included arXiv and public
web queries about OS linear growth, separated and coinciding-point
tests, Gaussian Wick products, hafnian and packing bounds, positivity
of homogeneous kernels, analytic Gram maps, quantization domains,
faithful representations and tensor powers, large-time heat limits
and mass determination from moving or binary probes. We also checked
for formal work on multichannel positivity and tensor reconstruction.
These checks supplement the [software search](queries.tsv).

We did not find the joint sharp exponents for the specific hierarchy
and shell norm above, the exact relation of the two formal
constructions including the reflection projection, or the specified
moving threshold test. The bounds on pairings have short elementary
proofs and could well occur elsewhere. A statement about two named Lean
interfaces depends on those interfaces. One should distinguish the
mathematics of the examples from the engineering achievement of making
the comparison checkable.

The [preprint](../paper.pdf) combines a correspondence for specified
test spaces, a criterion for the quantitative growth hypothesis and a
comparison with an explicit obstruction. The shrinking probes and
spectral decoder are described [separately](../docs/Scan.md).
The literature gives ample precedent for tensor reconstruction,
positive kernels, extraction of a gap from exponential decay and the
individual representation-theoretic arguments.
