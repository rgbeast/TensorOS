# Mathematical statement and conventions

Throughout, spacetime has one time coordinate and three space coordinates.
Each species $a$ has a prescribed nonnegative rank $r(a)$. A label is a
species and a list of $r(a)$ indices from $\{0,1,2,3\}$. The labels
describe Hermitian bosonic components with the tensor power of the vector
action. All mixed words are included. Rank zero is allowed. There is no
finiteness assumption on the set of species in the main theorems.
A finite list of labels has finitely many polarization choices.

## Distributional input

Write $\mathcal E_n=(\mathbb R^4)^n$ in time-first coordinates. A word
$i$ of length $n$ defines a continuous complex-linear functional $S_i$ on

$$
 \mathcal S^0_n=\{f\in\mathcal S(\mathcal E_n)\mid
    D^k f(x)=0\text{ for all }k\ge0\text{ whenever some }x_a=x_b,\ a\ne b\}.
$$

The subspace carries the induced Schwartz topology. This continuity
requirement, the E0 part of the assumptions, is built into
[`Distributions`](../TensorOS/EuclideanTests.lean). Accordingly the
Euclidean data do not resolve a distribution supported only on a
coincidence diagonal. This convention also applies to the output of the
reverse construction.

[`Euclidean S`](../TensorOS/Reconstruction.lean) packages the following
assumptions. [`Basic S`](../TensorOS/GappedReconstruction.lean) omits E4.

* [Normalization](../TensorOS/Vacuum.lean) gives $S_\varnothing(f)=f(0)$.
* [E1](../TensorOS/WeakCovariance.lean) is common real translation
  invariance and covariance under $\mathrm{SO}(4)$. For a rotation $U$,
  $S_i(f\circ U)=\sum_b U_{bi} S_b(f)$ where the matrix coefficient
  is the product over all tensor indices. The species at each site stays
  fixed.
* [E2](../TensorOS/Packets.lean) uses arbitrary joint Schwartz packets
  supported in $0<t_1<\dots<t_n$. Given two packets $a,b$, reverse the
  order on $a$, reflect its time coordinates, conjugate its test function
  and concatenate with $b$. Multiply the resulting reading by
  $(-1)^{N_0(a)}$, where $N_0(a)$ counts all time indices in its labels.
  The matrix of readings on any finite family, including mixed lengths
  and the empty packet, is positive semidefinite over $\mathbb C$.
* [E3](../TensorOS/Permutations.lean) is simultaneous permutation symmetry
  of the arguments and labels, without a statistics sign.
* [E4](../TensorOS/Cluster.lean) is spatial clustering. For two fixed flat
  tests and a large spatial separation, their translated joint reading
  approaches the product of the individual readings. The quantifier
  runs over translations for which the translated product is itself an
  admissible flat test. In particular, the condition is effective on
  compactly supported packets, with no cross coincidences at large
  separation. It includes empty blocks.

Under normalization, E1 and E3, [`reflection_iff`](../TensorOS/Reality.lean)
identifies E2 with the conjunction of nonnegativity of the real part of
the quadratic form and the time-reflection reality identity

$$
 \overline{S_i(f)}=(-1)^{N_0(i)} S_i(\overline{f\circ\theta}),\qquad
 \theta(t,\mathbf x)=(-t,\mathbf x).
$$

No analytic extension or arity bound is assumed in this equivalence.

## What it means to reconstruct

The output $B_i$ acts on the full joint Schwartz space. The convention
change for the Minkowski coordinates is the continuous linear equivalence
`transport n`. See [TensorWightman.TimeFirst](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/TimeFirst.lean).
The [Wightman record](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/WightmanAxioms.lean) contains
normalization, joint positivity, proper orthochronous Poincaré covariance,
locality on spacelike test supports, distributional spectral support
including momentum conservation, and clustering.

Let $D=\operatorname{diag}(\mathrm i,1,1,1)$ and $p_i=\mathrm i^{N_0(i)}$.
The [ordered pairing](../TensorOS/Reduction.lean) `Boundary S B` requires a
holomorphic representative on the tube of successive future imaginary
differences, with the prescribed tempered boundary and compact ordered
Wick identities. There is no positivity condition on the first imaginary
time in this tube. The first relative momentum vanishes. Positive absolute
times are used in E2.

[`FullBoundary S B`](../TensorOS/FullPairing.lean) requires a single
family $F$ having this same spectral representative, analytic on a larger
[union of rotated and permuted tubes](FullPairing.md), with

$$
 S_i(f)=\int_{\mathcal E_n}p_i F_i(Dx)f(x)\,d^{4n}x
 \qquad (f\in\mathcal S^0_n).
$$

Absolute integrability and a polynomial bound away from coincidences are
part of the conclusion. On the original tube $F_i$ agrees with the
canonical spectral transform of $B_i$. Boundary convergence holds on
every joint Schwartz test as the imaginary part tends to zero within
the tube. The uniqueness claims concern distributions, and holomorphic
values on the domains in the statement. Values assigned elsewhere to
total Lean functions are immaterial.

## Quantitative theorem

For the coordinate seminorm $Q_m$ take the supremum over all coordinate
derivatives of orders at most $m$, using the common weight
$(1+\sum_j x_j^2)^{m/2}$. [`OriginalGrowth S`](../TensorOS/OriginalGrowth.lean)
requires that for **each finite set of species** there exist an integer
$s>0$, $\alpha>0$ and a real $\gamma$ such that for all nonempty words
in this set,

$$
 |S_i(f)|\le \alpha (n!)^\gamma Q_{ns}(f).
$$

Then `tensor_os_original` gives, under `Euclidean S`, a unique $B$ with
`FullBoundary S B`, all Wightman axioms, and on each such finite set of
species an integer $w>0$ and $A,D_0>0$ such that

$$
 |B_i(\mathrm{transport}_n f)|\le A D_0^{n^2}Q_{nw}(f).
$$

The input and output constants may differ. [Arity](Arity.md) explains
the passage to the equivalent square family of Fréchet seminorms and
the proof that the order stays linear. Under `Basic S` alone,
[`DiagonalGrowth S`](../TensorOS/RealDiagonalCriterion.lean) and
[`OriginalGrowth S`](../TensorOS/OriginalGrowth.lean) are
[equivalent](../TensorOS/DiagonalEquivalence.lean).
The latter can also be tested using [a sequence of finite tables](Growth.md).
Each table on a finite species set consists of capped integer readings
of reflected squares of packets at rational centers. Bounded scores on
every finite species set characterize growth. Failure forces divergence
on one such set. These criteria concern the arity-uniform estimate.
[Sampling](Sampling.md) distinguishes it from the exact per-word
criterion for existence.

## Range, inverse and operators

The [two-sided theorem](../TensorOS/LaplaceEquivalence.lean) is the
equivalence of types

```lean
TensorOS.tensorEquiv r : WightmanRange r ≃ SchwingerRange r
```

The right side requires `Euclidean S ∧ LaplaceBound S`. Several
[alternative conditions](Laplace.md) give the same range. The inverse
direction [`tensor_os_reverse`](../TensorOS/Correspondence.lean) uses the
Wightman axioms alone. It does not claim the factorial input estimate for
every Wightman family.

For the operator-level conclusion, `tensorEquiv_operators` constructs a
cyclic system on the generated Borchers domain stable under all joint
packets. Relative to any matching system the unitary intertwiner is unique.
[Hilbert](Hilbert.md) identifies its space and the reflected Euclidean
packet space. Tensor rank alone imposes no stress normalization, Ward
identity for a stress tensor, spin gap or gauge dynamics.
