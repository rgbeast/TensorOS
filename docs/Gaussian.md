# Sharp exponents for a clustered scalar example

Section 15 of [the manuscript](../paper.pdf) gives the proof. This
guide specifies the family and lists the relevant files. The
[literature review](../audit/PriorArt.md#gaussian-examples) separates
the Gaussian and positivity arguments from the quantitative comparison.

## The family and its interpretation

On distinct points of four-dimensional Euclidean space put

$$
 W_n(x)=\sum_{\pi}\prod_{\{j,k\}\in\pi}|x_j-x_k|_2^{-2},\qquad
 G_{p,n}=W_n^p .
$$

The sum is over perfect matchings. Its value is one at length zero
and zero at odd length. $p$ is a nonnegative integer with $G_{0,n}=1$.
For positive $p$ one obtains the same combinatorics by inserting a
product of $p$ independent massless Gaussian scalars at each site.
A Wick power of a single field has different combinatorics.

The [constructed hierarchy](../TensorOS/MasslessFields.lean) integrates
these densities against joint Schwartz tests flat to every order on
each coincidence diagonal. Every $p$ gives Euclidean axioms including
clustering, OS II growth and a unique Wightman hierarchy with the
quantitative output bound. The example does not define contact terms
or a renormalized operator product at a point. For $p>0$ the reflected
two-point value for a single insertion at height $t>0$ after a further
time shift $s$ equals $(2t+s)^{-2p}$, and the one-point value vanishes.
[MasslessGap](../TensorOS/MasslessGap.lean) excludes every positive
energy gap.

## The bound

Fix integers $b>0$, $q,e\ge0$. Ask whether there exists a single $C\ge1$
such that for **every** $n\ge1$, $\delta>0$ and compact flat test $f$
supported at pairwise Euclidean distances at least $\delta$,

$$
 |S^{(p)}_n(f)|^b
 \le C^n (n!)^q\left(1+\delta^{-ne}\right)\|f\|_1^b .
$$

[Gaussian.sharp](../TensorOS/MasslessShell.lean) proves exactly

$$ pb\le4q\qquad\text{and}\qquad pb\le e . $$

Both endpoints are attained. Rational powers are encoded by clearing
denominators. [ExactShell](../TensorOS/ExactShell.lean) transfers the
point and joint integral bounds **without changing their constants**.
For necessity test normalized bumps at a strict separation $\rho<\delta$
and then take $\rho$ up to $\delta$. This step uses continuity in
$\delta$ and positivity of the distance from collisions.

In the multichannel system of [Boston](../audit/aperanton/README.md)
the channel bound at positive length is

$$
 |M_a(f)|\le \Big(\prod_j C_{a_j}\Big)(n!)^2
               \Big(1+\delta^{-\sum_j h_{a_j}}\Big)\|f\|_1 ,
 \qquad C_a\ge1,\quad h_a\in\mathbb N.
$$

There is no additional factor for distance from the origin. On a
single scalar this fixes $b=1$ and $q=2$, leaving $e$ free. Thus the
bound holds precisely for $p\le8$. The threshold is specific to this
inequality. [ChannelMixing](../TensorOS/ChannelMixing.lean) preserves
its form under any fixed finite linear change per output label.
Consequently for $p>8$ even [finite channel mixtures](../audit/aperanton/Exclusion.lean)
cannot recover the scalar on the entire compact core. Moreover, the
[physical partner](../audit/aperanton/ArityCost.lean) admits exact
representations by finite sums of physical words with uniformly
exponential weighted coefficient cost if and only if $p\le8$, even if
the systems may vary with the order. The
[definition of cost and lower bound](../audit/aperanton/Lift.md#arbitrary-finite-combinations-of-physical-words)
use the channel constants of the chosen system. This leaves open
other formulations and infinite limiting procedures.

## Proof guide

1. [MasslessSpinor](../TensorOS/MasslessSpinor.lean) evaluates an
   iterated Gaussian integral on two real two-dimensional spaces.
   At the reflected difference of positive-time points the integrand
   is a rank-one kernel. [MasslessReflection](../TensorOS/MasslessReflection.lean)
   gives positivity of the reflected covariance.
2. [WickMasks](../TensorOS/WickMasks.lean),
   [WickPairings](../TensorOS/WickPairings.lean) and
   [WickLimit](../TensorOS/WickLimit.lean) recover the pairing sum by
   finite differences of an exponential. At degree $n$ every site must
   occur exactly once. Any term missing a site cancels. At degree
   below $n$ there is always a missing site.
3. In the two-block exponential the within-block factors can be
   taken into the coefficients of a congruence. Only the cross
   kernel needs to be positive. Use [Schur powers](../TensorOS/WickPositive.lean),
   the exponential series and [WickTransfer](../TensorOS/WickTransfer.lean).
   This gives mixed reflection positivity without a diagonal variance.
   Vanishing cross entries under spatial escape give
   [factorization](../TensorOS/MasslessCluster.lean).
4. In a sup ball of radius $r\ge\delta/2$ there are at most
   $(6r/\delta)^4$ sites. The resulting
   [row bound](../TensorOS/MasslessPacking.lean) is
   $72\sqrt n\,\delta^{-2}$. The [upper estimate](../TensorOS/MasslessUpper.lean)
   uses $n^{n/4}\le e^{n/4}(n!)^{1/4}$ for one pairing sum.
5. An [integer box](../TensorOS/MasslessLattice.lean) of $(8r)^4=n$
   sites at separation one gives $W_n\ge r^n$, forcing $pb\le4q$.
   Two sites at vanishing separation give the independent restriction
   $pb\le e$. [MasslessOrders](../TensorOS/MasslessOrders.lean)
   proves the sharp point version.

[Examples with a pseudoscalar](../audit/aperanton/Lift.md#three-separation-tests)
separate the channel, reality and positivity restrictions. The
[finite-order agreement examples](Growth.md) about the OS II
condition itself have a different purpose and do not impose clustering.
