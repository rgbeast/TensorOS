# How little of an ordered component determines it?

Fix an arity $n$ and one strictly ordered configuration $a$. A family of
normalized compact probes can be chosen once at $a$. Their supports shrink
to $a$ in all $4n$ coordinates. An infinite set of readings on each of a
countable family of rays determines the entire component distribution of
a normalized hierarchy satisfying E1, E2 and E3. The statement applies
before the existence of a tempered Wightman reconstruction is known.

## Geometry and analytic uniqueness

Choose a countable dense set $y_j$ in the ordered chamber. For $j,k\ge0$
put

$$
 t_{jk}=\frac{1}{(j+k+1)(1+\|y_j-a\|)},\qquad
 x_{jk}=a+t_{jk}(y_j-a).
$$

[`Germ.test`](../TensorOS/SparseProbes.lean) is a smooth test of integral
one and $L^1$ norm one, supported in the ordered chamber within
$t_{jk}^{k+1}$ of $x_{jk}$. The triangle inequality places its support
within $1/(j+k+1)$ of $a$. Thus each neighborhood contains the supports
of all but finitely many of these tests.

Suppose two ordered real analytic densities give readings whose difference
in absolute value is at most $t_{jk}^{k+1}$ for infinitely many $k$ on
each ray. For their difference $H$, local Lipschitz continuity near $a$
gives $|H(x_{jk})|\le (1+C)t_{jk}^{k+1}$ along the same subsequence,
eventually. A nonzero germ of $H(a+t(y_j-a))$ at zero would be $t^m g(t)$
for some finite $m$ with $g(0)\ne0$. Dividing by $t^m$ contradicts
continuity. Analytic uniqueness on $[0,1]$ gives $H(y_j)=0$, and density
gives equality on the entire chamber. See
[SparseRays](../TensorOS/SparseRays.lean) and
[SparseUniqueness](../TensorOS/SparseUniqueness.lean).

[TraceRigidity](../TensorOS/TraceRigidity.lean) extends the equality
to all noncoincident configurations. Its argument varies one coordinate
while another separates the points. [Flat pairing](FullPairing.md) now
identifies the functionals on their entire domain.

## Two different uses

1. **Uniqueness from integer readings.** At $(j,k)$ divide the real and
   imaginary parts by $w=t_{jk}^{k+1}/2$ and take the two integer floors.
   Equal pairs imply distance at most $2w$ between the original readings.
   [`Germ.code_iff`](../TensorOS/GermCode.lean) states that equality of a
   component is equivalent to infinitely many matching codes on every
   ray. Distinct components have a ray on which all sufficiently late
   codes differ. The resolution tends to zero rapidly. The integers are
   unbounded, and the theorem gives no finite decision procedure.
2. **A range test and an inverse.** Use the complex span of the probes,
   even after passing to a prescribed infinite subsequence on each ray.
   It is a determining system in the sense of the [Laplace criterion](Laplace.md).
   Its countable inequalities involve finite linear combinations of
   exact readings. [`Germ.correspondence`](../TensorOS/SparseCriterion.lean)
   works with an arbitrary finite prefix discarded separately on each ray.
   The more general `Germ.subsample` works with `checked_correspondence`.
   The inverse limit uses the same span. This use requires only the
   additional growth condition to be checked on the sparse system.
   The ambient Euclidean axioms still refer to the whole hierarchy.

## Fixed orders

For two hierarchies in the reconstruction range,
[`SchwingerRange.code_through`](../TensorOS/GermCode.lean) equates
the integer agreement condition through order $d$ with equality of
the Wightman kernels through that order. Forward inversion never mixes
arities. Reverse inversion may rotate and permute components, always
within the same order. In particular the [PC-141 client](../applications/README.md)
uses $d=2$ for the probe and $d=4$ for the low-order stress assumptions.
This implication compares two already admissible hierarchies. It does not
extend a prescribed finite truncation to a full theory.
