# Starting from point functions

[PointOS](../TensorOS/PointExtension.lean) gives a third formulation of
the problem. Its starting data are ordinary complex functions $A_i(x)$
for every mixed tensor word $i$ of finite length $n$. Only distinct
configurations enter. The total functions in Lean may be assigned
any values at coincidences.

## A qualitative equivalence

Call the coefficients moderate if each is continuous off the diagonals
and satisfies

$$
 |A_i(x)|\le C_i\left(\frac{1+\|x\|_\infty}{\delta}\right)^{N_i}
$$

for $0<\delta\le1$ and $\|x_j-x_k\|_\infty\ge\delta$ for distinct slots.
The constants $C_i\ge0$ and $N_i\in\mathbb N$ may vary with the word.
The other requirements are the unit at order zero, pointwise
translation and rotation covariance with tensor mixing, simultaneous
permutation symmetry and positivity of the matrix

$$
 K_A(a,b)=\epsilon_i A_{i^\vee j}(Jx_n,\ldots,Jx_1,y_1,\ldots,y_m)
$$

for arbitrary finite lists of pairs $a=(i,x)$, $b=(j,y)$ with strictly
increasing positive times in each block. Here $\epsilon_i$ is the
product of the time signs, $i^\vee$ reverses the left word, $J$ reverses
time and positivity permits complex coefficients.

[`basic_iff`](../TensorOS/PointExtension.lean) proves that these
hypotheses are equivalent to the existence of a unique basic
hierarchy $S$ with `FullDensity S A`. In particular the input need
only be continuous at distinct configurations. The conclusions include
**real analyticity** there, absolute integrability with every joint
flat test, and

$$ S_i(f)=\int A_i(x) f(x)\,dx . $$

The vanishing jets absorb the inverse powers in the bound, so the
integrals give continuous functionals. The covariance and permutation
identities pass through the integrals by change of variables.
[PointPackets](../TensorOS/PointPackets.lean) and
[PointCriterion](../TensorOS/PointCriterion.lean) identify positivity
of packets with positivity of the matrix at points. In one direction,
evaluate the Gram matrix on normalized bumps and pass to the limit.
In the other, use the Hilbert space of the point kernel and integrate
the point vectors against ordered packets. After this step the
distributional continuation argument gives analytic densities.
Uniqueness on the compact core identifies them with the input functions
at all distinct points. The same formulas prove the reverse implication
for an existing basic system.

## Uniform control, continuation and clustering

Replace the per-word bound at positive length by
$C_i=(D n^a)^n$, $N_i=nb$ with constants depending only on a finite
set of species. The resulting [`PointOS.Axioms`](../TensorOS/PointBoundary.lean)
are equivalent to existence of a unique basic flat extension satisfying
OS II growth. This equivalence uses the positivity and symmetries.
The estimate alone would not imply analyticity.

There is a unique family of tempered kernels with the quantitative
bound and the kinematic axioms related to these data by
`PointOS.Boundary`. The holomorphic representative has the input
Wick trace throughout the distinct Euclidean region and is unique
**on the rotated domain**. The proof identifies this pairing with
[the full distributional relation](FullPairing.md). There is no
additional assumption specifying values at contact points or
uniqueness of arbitrary representatives outside their domains.

For clustering one option is to require the mixed reflected point
entries to tend to $\overline{A_i(x)} A_j(y)$ as the right block
is moved forward by a nonnegative lag going to infinity and across
by a spatial displacement escaping to infinity. The quantifier
covers all such pairs of sequences. By
[`PointOS.cluster_iff`](../TensorOS/PointBoundary.lean) this is
equivalent to E4 in the presence of the basic axioms. In particular
it gives the physical cluster conclusion.

There is also a test at fixed step $s>0$. Define $D_a(t)$ to be
the real part of the diagonal $K_A(a,a)$ after moving its right
block forward by $t$, minus $|A_i(x)|^2$. It is nonnegative.
[PointSpectrum](../TensorOS/PointSpectrum.lean) gives

* E4 exactly when $\inf_{k\ge0}D_a(ks)=0$ for every $a$.
* The bound of the [gap criterion](Threshold.md) at $\mu$ exactly
  when $D_a(s)\le e^{-s\mu}D_a(0)$ for every $a$. With a physical
  partner obeying the Wightman axioms this is the energy gap condition.
* With the uniform axiom package, this inequality for one $\mu>0$
  already gives the unique quantitative Wightman partner with
  that energy gap.

Neither test requires division by a zero vector norm. The
[shrinking scan](Scan.md) gives a version with a changing configuration
at each lag.
