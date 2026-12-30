# The reverse question for prescribed scalar and tensor channels

Can a family given on the named channels come from an actual
`MCTensorSO4System` in Aperanton? The results here characterize that
range by conditions on the prescribed data. They also test the
differences between the hypotheses by constructing examples in Lean.
See [Equivalence](Equivalence.md) for the forward map covering *all*
sectors of an arbitrary supplied system.

## Prescribed data

Use all mixed words in the following labels, including the empty
word, on complex smooth compact tests off the coincidence diagonals.

| Label in `CurvatureChannelTag4D` | Number of slots | Realization in Cartesian TensorOS |
|---|---:|---|
| Scalar | 1 | Rank zero |
| Pseudoscalar | 1 | Alternating rank-four tensor |
| Stress | 16 | Rank two with ordered indices |
| Curvature | 256 | Rank four with ordered indices |

Names of components do not impose field equations or additional index
symmetries. The count is $274$. For the pseudoscalar, replace the
component by $\varepsilon_{\mu\nu\rho\sigma}$ times its value, with
$\varepsilon_{0123}=1$. This gives $1+256+16+256$ Cartesian labels.
This redundancy has a left inverse, by reading the ordered indices
$0123$. The [volume tensor identities](../../TensorOS/VolumeTensor.lean)
prove the determinant law, the odd time sign and the Wick factor.
Use [`spread`](LiftData.lean) for this operation on all words.
Denote the resulting array by $P(Y)$.

Let $C(Y)$ mean the four conditions of [`Common`](LiftData.lean).

1. $P(Y)$ is normalized at length zero.
2. $P(Y)$ is covariant under translations and proper Euclidean rotations,
   and symmetric under simultaneous permutations.
3. $Y$ satisfies the channel estimate, with constants at least one and
   nonnegative integer exponents, for every positive separation. See
   [the precise bound](README.md#what-the-external-theorem-assumes).
4. Each $Y_a$ takes real values on real tests.

Let $Q_Y(c)$ be the quadratic form on any finite family of real
positive-time slab chains of $P(Y)$ with complex coefficients $c$,
including chains of unequal lengths and the vacuum.

## Two range theorems

In the following statements the extra labels may be chosen freely.
All occurrences of *system* mean the entire record specified by
Boston. Condition (R) is [the extra time-reflection identity](Equivalence.md#1-inputs)
for every word of the full system.

| Extension of $Y$ | Necessary and sufficient conditions | Proof |
|---|---|---|
| Some system | $C(Y)$ and $\operatorname{Re} Q_Y(c)\ge0$ for every choice | [`bare_iff`](LiftTheorem.lean) |
| Some system satisfying (R) | $C(Y)$ and $Q_Y(c)\in[0,\infty)$ for every choice | [`intrinsic_iff`](LiftReflection.lean) |

In particular, requiring (R) at this level is equivalent to
strengthening real-part positivity to full positivity. The forward
implications use restriction of the original chain inequalities,
the prescribed sector matrices, parity and reality.
For the second converse, positivity gives the adjoint identity
after extension from chains to the joint tests. Together with reality
this is the separate time law on the supplied words.

The witness for sufficiency has zero values on words containing
other labels. Such a label has positive sign and zero basis expansion.
Vacuum normalization is preserved. Terms with an extra label drop
out of the positivity test. The proof constructs the four-sector basis,
the real tensor powers, their complex Wick conjugates, the boost
holomorphy and the full list of structure fields. Compare the earlier
[Aperanton construction of Kronecker sector laws](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/IdentityCoverSpecSO4AndReflDischarge4D.lean#L1290-L1338).
Our clients [LiftBasis](LiftBasis.lean), [LiftActions](LiftActions.lean)
and [LiftParity](LiftParity.lean) verify the required facts directly
in the selected import environment. This is an algebraic realization.
It does not construct plaquettes or loops on a lattice.

The construction also yields a [unique projected family](LiftProjection.lean)
satisfying the second condition with the same real vacuum interference
data as any family satisfying the first. Its Hilbert space embeds as
the closed span of the named chains in the original one. This isometry
preserves vacuum and every positive-time shift, even before imposing
(R). See [LiftDynamics](LiftDynamics.lean). Cluster and gap tests on
this subspace concern the subspace. For an unrestricted system a
positive bound there alone would not verify the same bound on other
sectors.

## Three separation tests

Write $G_p$ for the [massless hierarchy](../../docs/Gaussian.md)
with exponent $p\in\mathbb N$. For $z\in\mathbb C$, let $Y_z$ multiply
its word of length $n$ by the product of the following site weights,
in the order of the table above,

$$ (1,z,0,0). $$

See [the model](LiftModel.lean), [Gram calculations](LiftGram.lean)
and [sharp classification](LiftSharp.lean). For $z=-\bar z$ the odd
time sign gives the required conjugate weight on the reflected side.
The resulting Gram is a diagonal congruence of a positive Gram. This
check also works at $p=0$, when $G_0$ is identically one.

**1. Factorial obstruction.** Prescribing only the scalar $G_p$ is
possible in some system satisfying (R) exactly for $p\le8$.
Necessity follows from the sharp factorial power $p/4$. Sufficiency
uses $Y_0$. For the full prescription, $Y_z$ can be realized with (R)
exactly for $p\le8$ and $z=0$. The real compact test at two distinct
sites with one scalar and one pseudoscalar forces the vanishing under
(R). For $p>8$ [Exclusion](Exclusion.lean) rules out even recovery of
the scalar by any fixed finite mixture of channels in a bare system.
For $p>0$ these are clustered examples with zero energy threshold.

**2. The real structure.** For $1\le p\le8$, take $z=\mathrm i$.
TensorOS gives the full clustered correspondence with the channel
estimate. The nonzero scalar–pseudoscalar entry on a real test is
imaginary. No bare system can agree on these very labels. This
[example](LiftComplex.lean) concerns a prescribed choice of labels
and phases. A complex change of fields changes the reality test.
The factorial obstruction in the preceding example survives all
fixed finite linear mixtures.

**3. The positivity test.** For $0\le p\le8$, put

$$ Z=Y_0+\mathrm i\big(Y_{\mathrm i}-Y_{-\mathrm i}\big). $$

This array is real on real tests. Even for complex coefficients the
perturbation of its quadratic form is purely imaginary, since each
quadratic form inside the difference is real. The real part stays
nonnegative. But the scalar–pseudoscalar two-point entry is $-2G_p$,
even under simultaneous reflection of its arguments despite its odd
channel sign. Thus [`weak_is_strict`](LiftSkew.lean) exhibits data in
the first range and outside the second. These data arise from an
actual record by the explicit witness above. They cannot contradict
the multichannel reconstruction theorem, whose extra hypothesis is
precisely what fails.

## Smaller comparisons

For readers checking the identification step by step, the first
clients treat selected tensor words without a pseudoscalar
([Transfer](Transfer.lean), [StateSpace](StateSpace.lean)).
[NamedBoundary](NamedBoundary.lean) includes the alternating tensor,
the ordered and full-tube comparisons, and convergence against joint
Schwartz tests. [NamedSpace](NamedSpace.lean) and
[NamedDynamics](NamedDynamics.lean) give the corresponding subspace
and time evolution. They require no conclusion about invisible
channels outside that closed span.

## Arbitrary finite combinations of physical words

What if the readout itself changes with the number of insertions?
The following question concerns **physical distributions on all joint
Schwartz tests**. Use a system satisfying (R). Write $W_a$ for its
physical words and $P$ for the coordinate change. Represent a scalar
distribution of order $n$ by a finite sum, with its cost measured using
the actual constants $C$ in the system's shell bound.

$$
 D_n=\sum_j z_j P W_{a(j)},\qquad
 L_n=\sum_j |z_j|\prod_k C_{a(j)_k}.
$$

No compatibility is imposed between the lists at different orders,
even on the choice of system. The coefficients may be complex and
need not factor across insertions.

* [ChannelCost](ChannelCost.lean) proves a more general equivalence.
  An equality of this form for a reconstructed component $D_i$ holds
  exactly when its compact Euclidean functional is the sum of the
  native compact functionals with coefficients $p_i z_j w_{a(j)}$.
  Here $p_i$ and $w_a$ are the two products of Wick phases. The
  equivalence applies also when the left input was obtained separately.
  It uses analytic uniqueness in both directions. For a continuous
  density, absolute values and shrinking tests now give the bound
  $2(n!)^2 L_n$ at unit separation. First sum the estimates at strictly
  smaller separation and only then take the limit. No bound on the
  singularity exponents uniform in $n$ is needed.
* [ArityCost](ArityCost.lean) applies this to the physical partner of
  $G_p$. For every positive integer $r$ and $n=(8r)^4$, any such
  representation has $2(n!)^2L_n\ge r^{np}$. Thus if $p>8$ and $B\ge1$,
  then $r>2B\cdot 8^8$ forces $L_n>B^n$. Conversely for $p\le8$ the lift
  above works with a single scalar word and a unit phase at each order.
  Hence a uniform exponential cost is possible **exactly** for
  $p\le8$ (`exponential_cost_iff`). In particular a fixed finite
  physical substitution per site has cost
  $(\sum_j |u_j| C_{a_j})^n$ and cannot work for $p>8$.

The lower bound concerns the entire weighted cost.
It is conditional on exact representation at the order in question.
We neither produce a representation of superexponential cost nor
exclude limits of observables.
