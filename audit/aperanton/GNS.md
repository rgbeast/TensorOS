# States, representations and fields on both sides of the comparison

This is a guide to the optional cross-project proofs in
`AperantonAudit.AllSectors.GNS`. Start with
[the hypotheses and phase conventions](Equivalence.md). Take an
arbitrary system $A$ satisfying the time-reflection identity (R).
For bare input first apply [the projection](AllCanonical.lean).
This leaves the original Euclidean OS datum unchanged. All references
to physical states then concern the **projected** system.

The [independent client](Composition.lean) already obtains from
Boston's work a GNS Poincaré action, continuous translations, and a
linear isometry to the complex OS space preserving vacuum and real
time. The original [proof of the isometry](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10207-L10305)
constructs it by specifying images on packets (`hJ_single`).
The [system theorem](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10497-L10535)
states an existence result. It does not assert surjectivity.
Our proof uses the actual packet prescription. The distinction is
essential. Arbitrary isometries preserving the vacuum and one group
of translations need not have that prescription.

## Four maps

Write $E$ for the TensorOS reflection completion and $O$ for the
complexification of Boston's original reflection completion. Let
$G$ be the GNS Hilbert space `mcGNSHilbert` of the native physical
distributions $W_a$. Let $T$ be the TensorWightman physical space
for the Cartesian distributions $B_i$. The arrows below are unitary.

$$
\begin{array}{ccc}
 E & \xrightarrow{\ P\ } & T \\
 {\scriptstyle R}\downarrow & & \downarrow{\scriptstyle U}\\
 O & \xleftarrow{\ J\ } & G .
\end{array}
$$

Here $R$ is fixed by compact Euclidean slab states. $P$ is fixed
by Wick continuation. $U$ is fixed by physical packets and $J$ by
the original `mcOSWightmanState`. The following are the main endpoints.

| Result | Required beyond $A$ and (R) | Declaration |
|---|---|---|
| $R$ onto, vacuum, every nonnegative time shift | None | [AllDynamics.unitary](AllDynamics.lean) |
| $J$ onto, vacuum, all spacetime translations | None | [GNSUnitary.onto and forced](GNSUnitary.lean) |
| Group law on $O$, translation formula and conjugation | None | [GNSAction](GNSAction.lean) |
| Joint Poincaré continuity on $G$ and $O$ in ordinary matrix coordinates | None | [GNSTopology](GNSTopology.lean) |
| $U$ from the positive completion of joint Cartesian packets | Kinematics, obtained without E4 | [GNSSpace.completion](GNSSpace.lean) |
| $U$ from any matching TensorWightman operator system, including all closed packet graphs | Such a system, which entails clustering | [GNSAgreement.any_system](GNSAgreement.lean) |
| $JUP=R$, with the same $U$ identifying both families of fields, boosts and heat | E4 or the Wightman axioms for $B$ | [GNSSquare.commutes](GNSSquare.lean), [GNSAgreement.complete](GNSAgreement.lean) |

The first four rows also hold for theories with degenerate invariant
subspaces. A positive spectral gap is never required. In the first
row the bare-input version does not even require (R).

## Why the packet isometry is onto

1. Suppose $v\in O$ is orthogonal to every native boundary state.
   In the holomorphic **state** tube the first imaginary position is
   future, as are all successive differences. The scalar vacuum tube
   only imposes the latter constraints. The heights
   $y_j=(j+1)\eta$ make every increment, **including the first**,
   equal to $\eta$. See [GNSCoordinates](GNSCoordinates.lean).
2. Pair the holomorphic state with $v$, move the pairing inside
   compact integrals and use the native weak boundary theorem.
   The trace is zero. Uniqueness of the weak trace on this tube makes
   the pairing vanish throughout the tube. See
   [GNSRaw](GNSRaw.lean) and [GNSZero](GNSZero.lean).
3. To identify the Wick values of the state tube, take the actual
   [translated native bumps](GNSBumps.lean) at a strictly positive
   ordered point. They eventually lie in disjoint positive slabs.
   Their pairings against each native chain converge to the corresponding
   matrix elements of the vector tube. This uses Boston's result on
   `stateWickDiff`. Compare [GNSTests](GNSTests.lean).
   After dividing by $w_a$ and combining Cartesian coefficients, the
   very same vectors converge in norm under $R$ by the TensorOS point
   limit. Density of the chain vectors identifies the limits.
   [GNSPoint](GNSPoint.lean) treats the empty word by normalization.
4. Thus $v$ is perpendicular to $R$ of all Euclidean point vectors.
   They are total, so $v=0$. The native packet Gram identity gives a
   unique unitary [by completion](GNSTotal.lean). Every linear
   isometry satisfying the same packet identity is this map.
   The [spatial shift](GNSSpatial.lean) follows from the spatial
   covariance of the vector kernel. In time-first notation,
   $J U_G(t,s)J^{-1}$ is `osRealTime` at $-t$ applied after
   `mcSpaceOpC` at $s$.

## The physical comparison

Let $|a,f\rangle_G$ denote a native packet with the Schwartz test
transported from time-last coordinates. Write $c_{iu}$ for the product
of the Haar coefficients selecting a basis word $u$ and $d_{ai}$ for
the reverse finite expansion of a channel word. Then

$$
 U |i,f\rangle_T = p_i^{-1}\sum_u c_{iu}w_u^{-1}|u,f\rangle_G,
 \qquad
 |a,f\rangle_G=w_a\sum_i d_{ai}p_i\, U |i,f\rangle_T.
$$

Non-unique expansions are allowed. [GNSPair](GNSPair.lean) uses
$\overline{w_a}\theta_a=w_a$. The [expansion](GNSExpansion.lean)
holds in the quotient, tested against a total set of packets. The
[Gram identity](GNSGram.lean) uses two different word lengths and a
joint test. This proves the assertions about $U$, including equality
of the algebraic spans before completion. [GNSSystem](GNSSystem.lean)
identifies the vacuum and all translations.

For commutation, test a mixed native vector tube against $JUv$.
Its boundary is the same as that of the Fourier–Laplace representative
of the functional $f\mapsto p_i\langle v,|i,f\rangle_T\rangle$.
The latter has the full state support including the initial momentum.
Equality of weak traces identifies the two holomorphic functions.
Their values at Wick points give $JUP=R$ on point vectors, hence
everywhere. See [GNSFunctional](GNSFunctional.lean),
[GNSTrace](GNSTrace.lean) and [GNSEquality](GNSEquality.lean).
This step fixes the maps simultaneously. Existence of separate
unitaries would leave open a possible symmetry of the state space.
[GNSDynamics](GNSDynamics.lean) also gives an independent argument
for real time via the heat semigroup and a Laplace transform.

## Boosts and continuity

A spatial rotation, a complex plane rotation and a second spatial
rotation give a single entire path in the complex orthogonal group.
Boston's decomposition reaches each embedded proper orthochronous
Lorentz transformation at imaginary angle. On the real axis the
Haar coefficient relation is the Euclidean intertwining identity.
The native matrix elements along the path are entire by
`hM_holo_rot01` and multiplication by fixed matrices. Continuing each
of the finitely many sums proves the relation at the Lorentz point.
The native phases and the Cartesian phases on the two sides must
both be included. See [GNSOrbit](GNSOrbit.lean) and
[GNSRows](GNSRows.lean).

The explicit [Borchers action](GNSBorchers.lean) on basis words and
the [frame isomorphism](GNSFrame.lean) identify the test pullbacks.
[GNSActionBasis](GNSActionBasis.lean) and [GNSPoincare](GNSPoincare.lean)
give $U U_T(g)=U_G(g)U$ under this isomorphism. The proof uses only
the packet prescription on an operator system. On the native space
itself [products of Schwartz functions](GNSProduct.lean) are total
and have continuous orbits. An isometry estimate gives
[joint continuity](GNSContinuity.lean). [GNSTopology](GNSTopology.lean)
checks exactly the ordinary topology on the translation vector and
Lorentz matrix. The statement quantifies over maps from any test
space, avoiding the introduction of an incompatible global instance.

## Unbounded fields

These are additional operators constructed in the comparison on the
existing GNS space. The [native domain](GNSInsertion.lean) equals
the range of `mcGNSEmbed`. A packet acts by left concatenation,
using joint tests after coordinate transport. `codes` has just one
coordinate per channel. It supplies indices for the packet algebra
and makes no scalar covariance assumption. The formal adjoint is
conjugate reversal. This proves descent through null vectors,
[closability and strong temperateness](GNSFields.lean) on that domain
without E4.

The change of fields uses the same finite sums as above.
[Factorization](GNSAppend.lean) under concatenation proves the
[product law](GNSOperators.lean). To prove the reverse expansion
one must check every right-hand packet. Equality only on the vacuum
would be insufficient. [GNSReadback](GNSReadback.lean) performs the
slotwise expansion with that right packet fixed.

With any matching TensorWightman system,
[GNSIntertwine](GNSIntertwine.lean) and [GNSCommon](GNSCommon.lean)
identify the finite invariant domains and the **closed graphs** in
both directions. Closure is taken after a finite sum on the common
domain. Neither essential self-adjointness nor commutation of arbitrary
stepwise closures with linear combination is claimed.
