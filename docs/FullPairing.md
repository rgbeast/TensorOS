# Recovering the complete Euclidean datum

The ordered trace in `Matches` only sees compact test functions supported where the time coordinates are strictly increasing. The identity in [FullPairing](../TensorOS/FullPairing.lean) holds on the entire Schwartz subspace of functions flat on all coincidence diagonals. The proof also establishes absolute integrability for each such test.

## Ordering charts

Write $X_n$ for the open set of all pairwise distinct configurations of $n$ events. Let $p=(U,\sigma)$ consist of a proper Euclidean rotation and a permutation. Its chart consists of configurations for which the times of $y_j=U x_{\sigma(j)}$ increase strictly. Write $S_i^{\rm ord}(x)=p_i F_i(Dx)$ for the ordered trace in the conventions of [Approach.md](Approach.md). The candidate density in a chart is

$$
 S_i^{(p)}(x)=\sum_b U_{bi}\, S^{\rm ord}_{b\circ\sigma}(y).
$$

Here $b$ runs over words with the same species and all possible polarization indices, and $U_{bi}$ is the product of the corresponding matrix entries. By E1, E3 and volume preservation each candidate represents the original distribution on compact tests within its chart. Since each candidate is continuous, local uniqueness gives pointwise equality on every overlap. The glued density `Separated.gather` is continuous on $X_n$. Its value on the diagonals can be set to zero.

## Uniform separation

For a fixed length the compactness proof covers $X_n$ with an
unspecified positive margin depending on $n$. To control factorial
growth there is also an explicit bound. For $n\ge1$ and any $x$ one
proper rotation satisfies

$$
 |(U(x_i-x_j))^0|\ge \frac{\|x_i-x_j\|_\infty}{8n^2}
       \qquad(i\ne j).
$$

Set $N=n^2$. For each nonzero ordered difference $v$, discard
directions $u\in\{0,\ldots,N\}^4$ with $2|u\cdot v|<\|v\|_\infty$.
Fixing the other three coordinates leaves at most one bad value in
a direction of maximal component of $v$. The union discards at most
$N(N+1)^3$ points. Rotate a surviving direction onto the time axis.
See [AxisGrid](../TensorOS/AxisGrid.lean) and
[QuantitativeOrder](../TensorOS/QuantitativeOrder.lean).

Sort the projections. If every distance is at least $0<\delta\le1$,
the resulting chart has successive gaps at least $\delta/(8n^2)$
and size at most $4\|x\|_\infty$. There is no gap test at lengths
zero and one. Forward-tube growth of the canonical spectral kernel in
TensorWightman bounds each term. The possible words and permutations
form a finite list at fixed length. The coefficients have modulus at
most one. Thus

$$
 |S_i(x)| \le C_i \left(\frac{1+\|x\|_\infty}{\delta}\right)^{N_i}.
$$

Here the constants belong to the fixed word. The
[arity-uniform converse](Growth.md) instead starts from control of
the real reflected squares, and uses the explicit projection cost
to obtain a common factorial estimate on a finite alphabet.

## Flat test space

Take $\delta$ equal to the minimum of one and the pairwise distances. In the small-distance case change one event to coincide with its nearest neighbor. All derivatives of a flat test $f$ vanish at the resulting tuple. Taylor's estimate gives $|f(x)|\le C(f)\delta^{2N_i}$. Independently one has $|f(x)|\le C'(f)(1+\|x\|)^{-2(k+N_i)}$ by Schwartz decay. Taking a geometric mean gives an integrable majorant for $S_i f$ once $k$ is sufficiently large. The constants are controlled by continuous seminorms of $f$.

The difference between the distribution and integral pairing is a continuous linear form on the flat subspace. Extend it by Hahn–Banach. It vanishes on compact tests inside each chart. A finite subcover then places its support in the coincidence set. [FlatDetermination](../TensorOS/FlatDetermination.lean) uses TensorWightman's flat-support theorem on compact tests and removes the compact-support restriction by a Schwartz cutoff. Consequently the difference vanishes on all flat tests. No choice of distribution supported on the diagonals affects this conclusion.

## The holomorphic atlas

Let $\mathcal T_n$ be the tube of future imaginary differences. For
each ordering chart pull this tube back by the complex linear map
$z\mapsto DU D^{-1}z_\sigma$. The union is `Separated.rotated n`.
Its Wick slice is **exactly** $X_n$. Any nonempty overlap contains a
relatively open real Wick patch. This follows by writing $z=Dx+iDy$
with $x,y$ real and observing that the rotated imaginary time gaps
depend only on $x$. The intersections are convex. Holomorphic
uniqueness upgrades the overlap identities to the full intersections.

[AnalyticAtlas](../TensorOS/AnalyticAtlas.lean) constructs `Separated.atlas`
and proves that it represents the same boundary on the original tube.
[AnalyticTrace](../TensorOS/AnalyticTrace.lean) proves uniqueness on the
union. The atlas is single-valued and respects the complexified action
of real Euclidean rotations, permutations with component transport, and
common complex translations. Outside the union the Lean witness is a
total function with no uniqueness requirement. In particular this proof
does not identify the union with the full permuted complex Lorentz
extension used in the scalar audit.

## The distributional result before growth

For a normalized hierarchy satisfying E1, E2 and E3, the same real charts
apply directly to the density from localization. [QualitativeRate](../TensorOS/QualitativeRate.lean)
uses the finite-order bound through length $2n$ for the real estimate above.
Together with [ordered real analyticity](Qualitative.md) this gives
[`E2.full_density`](../TensorOS/FullDensity.lean) on $X_n$, before any
tempered Wightman boundary has been supplied.
