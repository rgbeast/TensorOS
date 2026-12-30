# Reconstruction from compact tests and real chains

In the [flat formulation](Statement.md) the domain at length $n$ is
the subspace $\mathcal S_0$ of joint Schwartz functions vanishing with
all derivatives at every coincidence. There is an equivalent formulation
of the **quantitative** problem starting with no topology on the
functionals. It uses the space

$$
 \mathcal D_n^\circ=C_c^\infty\{x\in(\mathbb R^4)^n:x_j\ne x_k
 \text{ for }j\ne k\}.
$$

Here compact support must be contained in the indicated open set.
At length zero the space is $\mathbb C$. The maps in
[CoreDomain](../TensorOS/CoreDomain.lean) are complex linear. Joint
dependence on all events is allowed, also in the estimates.

## The four assumptions

Use the species, components and time signs of [Statement](Statement.md).
Fix a family $P_i$ of these algebraic maps, one per word.

1. The empty component evaluates the zero-site test at the unique point.
2. The translations, $SO(4)$ action including component mixing, and
   simultaneous permutations preserve the data in the sense of
   [CoreSymmetry](../TensorOS/CoreSymmetry.lean).
3. For a chain $a$ with word $i$ of length $n$, take a product
   $f_a=\prod_j f_j(x_j)$ of **real** smooth compact tests. Its factors
   are supported in positive time intervals with strictly disjoint,
   increasing closed slabs. Include also the empty chain. Reverse the
   order of the left word and time-reflect and reverse its sites. Let
   $K_P(a,b)$ be $P$ on this product with a right chain $b$, multiplied
   by $\epsilon_i=(-1)^{\#\text{ left time indices}}$. Require
   $\sum_{a,b}\bar c_a c_b K_P(a,b)\in[0,\infty)$ for arbitrary finite
   families and **complex** coefficients. See
   [SlabTest](../TensorOS/SlabTest.lean). There is no equality of
   lengths restriction.
4. For every finite species set $T$ there are $D>0$ and integers
   $a,b\ge0$ such that for every $n>0$, word in $T$ and joint test,

$$
 |P_i(f)|\le (D n^a)^n\left(\frac{1+R}{\delta}\right)^{nb}
       \int|f|.
$$

The last inequality applies whenever $R\ge0$, $0<\delta\le1$ and every
point at which $f$ is nonzero satisfies $\|x\|_\infty\le R$ and
$\|x_j-x_k\|_\infty\ge\delta$ for $j\ne k$. Larger constants are
permitted for a larger alphabet. There is no single assumed bound for
all species when there are infinitely many.

## Conclusions and proof

By [`CompactOS.extension_iff`](../TensorOS/CoreReconstruction.lean)
these conditions hold **if and only if** there exists a unique
extension $S$ satisfying `Basic` and `OriginalGrowth`. It has a
unique tempered partner with `Kinematics` and `OutputGrowth` and
the full flat Wick pairing. Kinematics records normalization, matrix positivity,
Poincaré covariance, locality and spectral support. Cluster is treated separately.
[BasicBoundary](../TensorOS/BasicBoundary.lean) also separates
clustering from the exact [Laplace criterion](Laplace.md) when
the growth hypothesis is absent.

Here are the main logical dependencies.

* For one word a bound with an arbitrary exponent $N$ yields continuity
  on $\mathcal D_n^\circ$ in the induced Schwartz topology. Localize to
  a ball small compared with its separation. The supremum cost of the
  shell there is controlled by a fixed multiple of the pointwise cost
  throughout the ball. Flatness, by Taylor expansion towards a collision,
  absorbs the inverse separation. A decaying integrable weight handles
  the remaining factor at infinity. To patch a compact test, split it
  with a smooth cutoff into $hf$ and $(1-h)f$ with $0\le h\le1$.
  The absolute values sum to $|f|$, so there is no loss proportional
  to the number of balls.
  [CoreLocal](../TensorOS/CoreLocal.lean),
  [CorePatches](../TensorOS/CorePatches.lean) and
  [CoreExtension](../TensorOS/CoreExtension.lean) implement this step.
* Extend continuously by Hahn–Banach on Schwartz space and then
  restrict to $\mathcal S_0$. The restriction is unique by density.
  The ambient extension need not be unique. Contact terms supported
  on the diagonals are invisible. The compact core is preserved by
  all the symmetries, so uniqueness transfers the identities.
* At a fixed length the complex span of slab products is dense for
  approximating the allowed packets in Schwartz topology.
  [SlabSpan](../TensorOS/SlabSpan.lean) expands complex site factors
  into real and imaginary parts. On any sufficiently small rectangle
  in the positive ordered region one can localize each factor with
  its own cutoff. Product determination then proves that every
  annihilator vanishes there. Patch compact supports, truncate
  noncompact packets and separate by a continuous functional.
  [SlabDensity](../TensorOS/SlabDensity.lean) gives a sequence of
  approximants. [SlabPositivity](../TensorOS/SlabPositivity.lean)
  passes the finite quadratic inequalities to the limit. In
  particular no positivity on a general joint packet was assumed.
* For a basic hierarchy, the [shell equivalence](../TensorOS/ShellBounds.lean)
  identifies item 4 with OS II growth. One direction uses a uniform
  pointwise bound and integration. For the converse one can test with
  normalized compact bumps in the separated open region. The
  [quantitative argument](Growth.md) transfers the resulting bounds
  to all joint flat tests. Extending a single functional by
  Hahn–Banach alone would not yield this uniform estimate.
* To demand clustering, the compact formulation can use
  `CompactOS.Cluster`. On each selected compact packet of the
  [time criterion](Threshold.md), for every $j\ge0$ there is an
  integer lag $k\ge0$ at which its centered diagonal is below
  $1/(j+1)$. [CoreReconstruction](../TensorOS/CoreReconstruction.lean)
  identifies this with E4 and with clustering of the physical partner.
  See also [the semigroup](Dynamics.md) for versions using only
  products of real factors.

A stronger condition [`ChannelShell`](../TensorOS/ChannelShell.lean)
uses constants $C_\alpha\ge1$, integer exponents $p_\alpha\ge0$,
all $\delta>0$, Euclidean pair separation and the bound

$$
  \prod_j C_{i_j}\,(n!)^2
  \left(1+\delta^{-\sum_j p_{i_j}}\right)\int|f|.
$$

It is independent of $R$. Taking maxima on finite alphabets proves
item 4. The [Gaussian examples](Gaussian.md) show strictness even
under E4. The bound persists under [finite site mixtures](../TensorOS/ChannelMixing.lean).

## If only the real part is positive

Replace item 3 by $\operatorname{Re} Q_P(c)\ge0$ for the same quadratic
forms. This defines `CompactOS.Weak` with the other three items.
Let $J$ act by time reflection on all sites. With $f^\#=\overline{f\circ J}$
set

$$
 P_i^*(f)=\epsilon_i\overline{P_i(f^\#)},\qquad
 P_i^+(f)=\tfrac12(P_i(f)+P_i^*(f)).
$$

The [adjoint](../TensorOS/CoreAdjoint.lean) is an involution.
Reversing the two blocks by permutation proves
$K_{P^*}(a,b)=\overline{K_P(b,a)}$. Thus $P^+$ restores full
positivity. [CoreProjection](../TensorOS/CoreProjection.lean)
checks covariance, preservation of the bound and
$P^+=P$ exactly for the fully positive inputs.

The average has an intrinsic characterization. For each single real
chain $a$ measure only

$$
  \operatorname{Re} Q_P(\varnothing+z a),\qquad
  z\in\{1,-1,\mathrm i,-\mathrm i\}.
$$

These are unchanged by projection. Subtracting opposite signs isolates
the real and imaginary parts of $K_{P^+}(\varnothing,a)$. These entries
determine the whole hierarchy, by [determination](Scan.md).
[QuadraticRecovery](../TensorOS/QuadraticRecovery.lean) proves uniqueness
of the positive array with these readings.
[ProjectedReconstruction](../TensorOS/ProjectedReconstruction.lean)
then gives its unique flat extension and physical partner.
This operation recovers the Hermitian part. Recovering the original
array would require additional information. The
[Aperanton experiments](../audit/aperanton/Lift.md#three-separation-tests)
exhibit a nonzero invisible perturbation.
