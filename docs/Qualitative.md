# Which analyticity is available without growth?

Assume the continuous flat-test functionals of [the statement](Statement.md),
normalization, E1 and E2. For the conclusion on all distinct configurations
also assume E3. Nothing in this note assumes E4.

## Real density and continuation in time

The reflected form on ordered positive-time packets gives a pre-Hilbert
space. Time shifts by $s,t\ge0$ on its two entries give a kernel depending
on $s+t$. Continuity and polynomial growth on each fixed diagonal follow
from the Schwartz bounds at that arity. Positivity and log convexity rule
out growth of the diagonal above its value at zero. The [one-gap
construction](../TensorOS/OneGap.lean) gives bounded holomorphic shifts on
the open right half-plane. No uniform bound across word lengths is needed.

[Localization](LocalizationPlan.md) recovers a continuous function on the
strictly ordered chamber. At fixed length the proof uses estimates on
a finite list of components up to twice that length.
[`E2.ordered`](../TensorOS/OrderedRecovery.lean) identifies this function
with the compact ordered pairings. The finite-depth version of the
[reflection recursion](Newton.md) now applies at point configurations.
The necessary finite bounds follow by continuity on compact sets at the
finitely many lengths selected by the chosen depth. The resulting
continuations coincide on overlapping time charts by the identity
theorem. The Vitali argument for spatial parameters uses uniform bounds
on compact sets and the common real interpolation nodes.

[`E2.temporal`](../TensorOS/TemporalTrace.lean) yields a function $G_i(x,z)$
jointly continuous with real spatial parameters $x$ and holomorphic in
all complex times with strictly increasing real parts. At real times it
is exactly the density at those sites. The time coordinates stored in
$x$ have no effect on the value.

## From rotated slices to all real variables

E1 gives the rotation identity between ordered densities wherever both
configurations are ordered. Choose four time directions spanning
$\mathbb R^4$ using small rotations in the three time-space planes.
These [directions](../TensorOS/TimeBasis.lean) allow a time insertion at
each site to vary along every coordinate of a real basis. Work locally
with all rotations preserving order. The complex-time extension and
joint continuity give a common disk and bound for the one-coordinate
extensions. There is an additional step from uniform slices to joint
analyticity.

Suppose the previous variables extend holomorphically to a ball of
radius $R$ and the next variable admits bounded holomorphic slices with
the previous variables real. Expand the new variable by the rational
interpolation of [Newton](Newton.md). At degree $m$ the previous-variable
coefficient is bounded by $2B$ on the real slice and by $B e^{8m}$
in the complex ball. To propagate the smaller bound to $w$ with
$\|w\|<R/256$, use the complex line

$$ z\longmapsto \operatorname{Re}w+128z\operatorname{Im}w. $$

The target is at $z=\mathrm i/128$. A [half-disk estimate](../TensorOS/HalfDisk.lean)
using the real part of $z^2-2\mathrm i z$ as barrier gives the bound
$2B(8/7)^m$. On the disk of radius $1/4$ the rational basis contributes
at most $2(5/8)^m$. Thus the resulting terms are dominated by
$4B(5/7)^m$. This [normal convergence](../TensorOS/CrossCoefficients.lean)
permits one more complex variable. The [finite iteration](../TensorOS/CrossAxes.lean)
and the real linear coordinate change give joint real analyticity.

The auxiliary result [`SCV.analytic`](../TensorOS/SeveralVariables.lean)
passes from complex Fréchet differentiability to analytic power series
in a proper complex normed space, for scalar-valued functions on open
sets. It uses directional Cauchy estimates, multilinear derivative
bounds and a Taylor remainder estimate. The proof builds on estimates
in TensorWightman. It does not import the theorem of several complex
variables from OSReconstruction.

[`E2.real_analytic`](../TensorOS/OrderedAnalyticity.lean) proves the
result in the ordered chamber. E3 and [real ordering charts](FullPairing.md)
give [`E2.full_density`](../TensorOS/FullDensity.lean) off the coincidence
diagonals. The reflection reality identity follows at this stage, and so
does [uniqueness from a single germ](Germs.md).

## What is still an assumption?

An analytic time trace need not come with a usable polynomial estimate
in its distance to the edge. The argument above provides local bounds
on compact subsets. A **tempered** boundary is obtained when the following
additional condition holds for each word, for some $C,N$ depending on it.

$$
 |G_i(x,z)|\le C(1+\|x\|+\|z\|+\sigma^{-1})^N
$$

Here $0<\sigma\le1$ is any lower bound on the real time gaps.
[`temporal_iff_laplace`](../TensorOS/TemporalCriterion.lean) identifies
this condition with the Euclidean [transform criterion](Laplace.md).
Sufficiency uses [the boost and support argument](TimeBoundary.md).
Necessity uses the canonical spectral kernel and uniqueness of the
time trace. The proof does not settle whether E0 through E4 alone imply
the polynomial estimate.
