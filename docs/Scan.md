# Shrinking product probes and one comparison per lag

These results use only the [basic Euclidean assumptions](Statement.md)
until a physical interpretation is requested. They are candidates for
a separate article. The main [TensorOS paper](../paper.pdf) uses the
one-step determination result and a different finite table criterion
for factorial growth. The three sets of measurements should be kept
distinct.

## The probes

For every length $n$ choose one point $x$ in $0<t_1<\cdots<t_n$.
For instance one may take times $1,\ldots,n$ and zero spatial
coordinates. Fix a dense sequence $y_j$ in the same chamber. Write

$$
 c_j=(1+\|y_j-x\|)^{-1},\qquad
 x_{jk}=x+\frac{c_j}{k}(y_j-x),\qquad j(k)=(\operatorname{unpair} k)_1 .
$$

The displacement is at most $1/k$ in sup norm. At $k=0$ use $x$.
Every direction is selected arbitrarily late by the first coordinate
of Lean's inverse pairing of natural numbers.
[ShrinkingArcs](../TensorOS/ShrinkingArcs.lean) and
[ScanProduct](../TensorOS/ScanProduct.lean) choose a real nonnegative
normalized product test at $x_{jk}$, supported within $2^{-k}$ and
with factors in disjoint strictly ordered positive time slabs. The
chosen radii can be smaller where needed. These choices are independent
of the theory and the component word.

For a word $i$ let $a_{jk}$ be its packet state and $v_i(y)$ its point
state. In particular $a_{j(k)k}\to v_i(x)$ even though the direction
can change at every step. For each fixed $j,m$,

$$ k^m\big(a_{jk}-v_i(x_{jk})\big)\longrightarrow0 . $$

Here and below convergence of vectors is in norm. To prove this,
[GramRegularity](../TensorOS/GramRegularity.lean) derives real
analyticity of a Hilbert-valued map from local real analyticity of its
scalar Gram kernel at each diagonal point. It uses ordered coordinate
monomials, an exponential coefficient bound and a bounded linear
factorization in an auxiliary Hilbert space. Apply this to point states
and use a local Lipschitz estimate on the shrinking supports. See
[ScanStates](../TensorOS/ScanStates.lean) and the
[earlier Gram and density results](../audit/PriorArt.md#analytic-vectors-and-recovering-a-threshold).

## Two consequences unrelated to a choice of energy

* [ScanTotal](../TensorOS/ScanTotal.lean) proves totality of the retained
  packet states whenever arbitrarily large levels are retained for
  every word and direction. One may choose different subsequences for
  different words. It follows that the products supported in any
  prescribed neighborhood of $x$ at each length are already total.
  An annihilator kills the analytic function of the parameter on each
  line, first near zero by its leading Taylor coefficient and then
  on the whole segment. Density of the endpoints finishes the proof.
* In [ScanCode](../TensorOS/ScanCode.lean) use the **vacuum reading**
  of the product, a complex number. Take the floor of each real
  coordinate after dividing by $2^{-k-1}$. Two basic theories have
  the same functional for the word exactly when the two integer
  coordinates agree at arbitrarily large assigned levels for every
  direction. One can replace equal codes by a difference of readings
  at most $C2^{-k}$ for one constant. The proof uses the analytic
  density on the connected set of distinct configurations. This is
  a product version of [determination by germs](Germs.md).

## Measuring a moving vector

For the rest of this note use **centered** readings. With the notation
of [Dynamics](Dynamics.md), define

$$
 D_{ni}(k,t)=\|L_{t/2}(I-P_\Omega)a_{j(k)k}\|^2 .
$$

Thus one reading uses a reflected two-block experiment and the
subtraction of the squared modulus of the packet mean. Replacing
the packet by the point vector at $x_{j(k)k}$ is also allowed.
Fix $s>0$, a trial energy $\mu\in\mathbb R$, and $d=e^{-s\mu}$.
[MovingSpectrum](../TensorOS/MovingSpectrum.lean) and
[ScanReadings](../TensorOS/ScanReadings.lean) prove the following
equivalence.

| Condition | Quantifier |
|---|---|
| One-step bound | `GridGap S s μ`, on the family in [Threshold](Threshold.md) |
| Upper | For every word and every $b>d$, eventually $D_{ni}(k,ks)\le b^k$ |
| Returns | For every word, direction $j$ and $b>d$, arbitrarily large $k$ have $j(k)=j$ and $D_{ni}(k,ks)\le b^k$ |

The last condition permits the successful subsequence to depend on
$b$ too. The bound at **exactly** $\mu$ follows. No assumption of
clustering or of a spectral calculus is needed to reach this conclusion.
With a full pairing and the Wightman axioms it is equivalent to the
energy gap condition. For $\mu>0$ and the hypotheses of the compact
formulation, the returns already imply clustering and reconstruction.

The independent [cluster test](../TensorOS/ScanCluster.lean) also
allows a freely chosen integer lag. For every word, $j$ and $m\ge0$,
there must be arbitrarily large assigned $k$ and some integer $l\ge0$
depending on $k$ such that $k^{2m}D_{ni}(k,l)\le1/(k+1)$.
This is equivalent to E4. It allows clustering with zero threshold.

## Why the moving test is sufficient

Let $R_k=L_{ks/2}(I-P_\Omega)$ and $u_k(v)=\|R_k v\|^2$.
The sequence decreases and satisfies
$u_{k+1}(v)^2\le u_k(v)u_{k+2}(v)$. Define

$$ V_d=\{v:\ u_{k+1}(v)\le d\,u_k(v)\text{ for all }k\}. $$

1. If one inequality fails for $v$, there are $b>d$, $\eta>0$
   and a neighborhood of $v$ in which the earlier square at that
   step is at least $\eta$ and the ratio exceeds $b$. Log convexity
   propagates the ratio. Monotonicity gives $u_k(w)\ge\eta b^k$
   throughout this neighborhood. Hence a convergent sequence of
   vectors with the returns rate on that ray must converge into $V_d$.
   See [DecayRates](../TensorOS/DecayRates.lean).
2. Rates with arbitrary slack above $d$ survive multiplication by
   any fixed power of $k$ and subtraction of any convergent sequence
   in $V_d$. Use an intermediate base and absorb a fixed polynomial.
   Applying the first observation to constant sequences proves closure
   under addition. The defining inequalities give closedness.
   See [DecaySpace](../TensorOS/DecaySpace.lean).
3. Project the analytic point curve on a ray onto $V_d^\perp$.
   If the projection has a first nonzero Taylor coefficient of order
   $m$, then multiplying the projected samples by $k^m$ yields a
   nonzero limit in $V_d^\perp$. The preceding two observations force
   the same limit into $V_d$, a contradiction. The approximation error
   is negligible after the multiplication. Use analytic continuation
   along the segment, density of the destinations and totality of
   point states. This proves the bound on all vectors. See
   [DecayGerm](../TensorOS/DecayGerm.lean) and
   [ArcDetermination](../TensorOS/ArcDetermination.lean).

## A binary test of the entire threshold

For a countable species set fix a surjective enumeration of triples
$(q,n,i)$ with $q\in\mathbb Q$. Schedule one triple at each $k$ so
each triple recurs infinitely often with every direction $j$.
[BinaryLag](../TensorOS/BinaryLag.lean) constructs such a schedule.
On that task let $d_q=\exp(-sq)$ and $Y=D_{ni}(k,ks)$.

* If $Y\le k d_q^k$, the bit must be one.
* If $Y>(k+2)d_q^k$, the bit must be zero.
* In between either answer is permitted. Comparing with $(k+1)d_q^k$
  is reliable whenever the absolute error in $Y$ is at most $d_q^k$.

A rational $q$ passes if for each word and each direction there are
infinitely many assigned ones at that $q$. A true gap makes the
first bound eventual for that word because of norm convergence.
The converse follows by absorbing $k+2$ into every slightly larger
exponential base and using the returns result.

[BinaryThreshold](../TensorOS/BinaryThreshold.lean) proves that the
pass set for each $q$ is $G_\delta$ in the binary sequence space.
The decoder takes the supremum of the nonnegative parts of all passing
rationals. It is Borel measurable with values in $[0,\infty]$ and
recovers the exact threshold for **every** reliable stream. This
includes zero and the infinite vacuum-only case.

The theorem counts comparisons of centered continuum data. Each bit
can require more than one raw measurement, and positive trial energies
require exponentially fine resolution. There is no certified error
from truncating the stream, no statistical sampling assumption and no
algorithm evaluating arbitrary Schwinger functionals.
