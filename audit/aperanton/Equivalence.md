# Comparing every channel, state and boundary value

The [independent check](README.md) establishes the scope of the earlier
result. This file describes our second set of Lean clients. They use
both libraries and prove statements **relating** their objects. No
implication in this file is used to prove the TensorOS correspondence.
The principal statements are [AllReconstruction](AllReconstruction.lean),
[AllLinks](AllLinks.lean) and [AllUniqueness](AllUniqueness.lean).
For the complementary construction in the other direction see
[Lift](Lift.md).

## 1. Inputs

Let $A$ be any instance of Boston's
[`MCTensorSO4System`](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L392-L486).
Write $M_a$ for the functional of a word $a$ on the entire label type
`FullChannelIdx4D`, $\theta$ for the one-site signs, $J$ for reflection
of Euclidean time, and $\theta_a=\prod_j\theta(a_j)$. The word $a$
need not consist of basis labels. The additional hypothesis for its
tube constructor is

$$
  M_a(f\circ J)=\theta_a M_a(f). \tag{R}
$$

Here $J$ acts on every site. This hypothesis is on the functionals,
distinct from parity compatibility of the matrices in $A$.
[Comparison.test_iff](Comparison.lean) identifies its joint test
domain with the compact core of TensorOS. The identification preserves
the test exactly. Its extension to flat tests follows later.

There are two versions of the [comparison](AllReconstruction.lean).

* With (R), `AllSectors.reconstruct` works on the supplied $M$.
* Without (R), `AllSectors.reconstruct_bare` works on the canonical
  family $M^+$. In particular, it invokes Boston's boundary theorem
  **on a system satisfying its extra hypothesis**.

The word *bare* still includes **all** fields of the original record,
including the quantitative bound, the real structure on real tests
and the complex representation data. Nothing here verifies that a
proposed continuum limit supplies such a record.

## 2. What the reflected form remembers

[AllProjection](AllProjection.lean) and [AllCanonical](AllCanonical.lean)
construct the record explicitly. Put

$$ M_a^+(f)=\tfrac12\big(M_a(f)+\theta_a M_a(f\circ J)\big). $$

The scalar part is taken from $M^+$, so it may have changed. Bases,
signs, decomposition, rotations, complex matrices and bound constants
are retained. Simultaneously reflecting the center of a translation
and conjugating a rotation by $J$ gives the right covariance.
Every slot with nonzero basis coefficient has compatible parity.
Averaging is compatible with the channel constants since $J$ preserves
volume and separation. Applying the operation twice gives the same
family.

The external pairing $Q(P,Q')$ on real chains is `mcPairVal`. Write
$K$ for `mcKern`. Reality makes the entries of $Q$ real. Swapping the
chains permutes the two blocks and mirrors the test, so
[the new pair](AllForms.lean) is exactly

$$ Q^+(P,Q')=\tfrac12\big(Q(P,Q')+Q(Q',P)\big)=K(P,Q'). $$

Consequently `mcForm` and `mcOSData` are literally unchanged.
The [abstract adjoint average](../../docs/Compact.md) agrees with
the lifted $M^+$. On this class the following properties are equivalent.

1. (R) holds.
2. $Q$ is symmetric.
3. $Q$ is complex matrix positive on every finite family.
4. The raw Cartesian array is positive on all real slab chains with
   complex coefficients in the full Hermitian sense.
5. This array extends uniquely to a `Basic` hierarchy with
   `OriginalGrowth`.

The real-part inequality in the definition of the system alone is
strictly weaker. The [explicit example](Lift.md#three-separation-tests)
shows why silently removing (R) would change the result.

There is also a converse uniqueness theorem. Take two systems with
possibly different sectors, signs and bases. The following data agree
in precisely the same cases.

| Data | Source |
|---|---|
| Canonical joint compact words $M^+=N^+$ | [AllProjection](AllProjection.lean) |
| All vacuum entries $K(\varnothing,Q')$ | [AllReadings](AllReadings.lean) |
| All values of $K$ | [AllUniqueness](AllUniqueness.lean) |
| The underlying real `mcOSData` records | [AllUniqueness](AllUniqueness.lean) |

For the vacuum-to-word direction a sparse subset suffices. Fix any
positive ordered center for a particular word. In the [shrinking
family](../../docs/Scan.md), suppose that for each ray there are
arbitrarily large assigned levels $k$ where the vacuum entries differ
by at most $C\,2^{-k}$ for one $C$. This is equivalent to equality of
that projected word as a functional. The argument combines analytic
determination with the equality of vacuum entries and projected
Euclidean values on the products. In the other direction, equality
of all the projected words gives the same kernel even if the signs
are different. A reflected vector with zero square has zero row. The
kernel comparison in [AllUniqueness](AllUniqueness.lean) uses this
fact to handle a possible sign change.

It follows that there is a **unique family of functionals** arising
from any system satisfying (R) with this OS datum. There need not be
a unique record of sector bases. In fact a change in sign at a label
forces every projected word containing that label to vanish. Translate
a product so its first slab moves across time zero and all the others
remain on the right. The same value is now a signed kernel entry.
Compare the two signs, use determination, then permute the chosen
site into first position. This proves [parity rigidity](AllSigns.lean)
on the visible words. It removes the ambiguity in Wick factors,
and [AllIntrinsic](AllIntrinsic.lean) proves equality of the resulting
boundary families and equality on the open tubes for a common
projected family. No claim of equality at points of an arbitrary
extension outside the tube is needed.

## 3. Transport of the representation and the Hilbert space

The [rotation decomposition](AllRotations.lean) writes any $R\in SO(4)$
as $U R_{01}(\alpha)V$ with spatial $U,V$. First align $Re_0$ by a
spatial rotation. After one planar rotation the remaining factor fixes
$e_0$, hence is spatial. The two parity laws assumed by $A$ now imply
the general one. For each sector $s$ we get a
[Cartesian action](../../docs/Cartesian.md). Its lift uses tensor
powers with the required time signs. It is unnecessary to assume an
embedding of every sector into a prescribed rank.

The finite site maps act on every slot. A [decoder](AllInput.lean)
recovers the native basis data from the arrays. For a non-basis label,
also use its finitely supported expansion from $A$. Denote by $d_{ai}$
the resulting finite list of coefficients for a word $a$ and Cartesian
words $i$. An index may occur more than once in this notation.
[AllWords](AllWords.lean) proves by induction in the length that the
**same** coefficients recover the compact functional and its chain
vector. The empty product has one choice with coefficient one.

The [pairing identity](AllPairing.lean) identifies all the reflected
Gram matrices, taking the Hermitian part when (R) is absent. Agreement
of Gram matrices yields an isometry on the quotient and completion.
For surjectivity, native chains are in the span of the Cartesian
states by the finite expansion and decoder. The dense family
`mcSumCurves` of the external construction lies in this span.
[AllSpace](AllSpace.lean) proves totality. The resulting
[unitary](AllDynamics.lean) from the TensorOS reflected space onto
`OSHilbertC (mcOSData A.hmc_os)` is uniquely specified on chains.
It maps vacuum to vacuum and intertwines **all** nonnegative time
shifts by density. This comparison is with the OS Hilbert space.
It does not assert that a separately defined embedding in the
original library is definitionally equal to this map.

At any single time $s>0$, simplicity of the fixed space is equivalent
to clustering of the reconstructed kernels. With a Wightman partner,
a squared norm bound $e^{-s\mu}$ on the vacuum complement at time
$s/2$ is equivalent to the stated energy gap. For $\mu>0$ the bound
itself implies simplicity and [gapped](AllReconstruction.lean) gives
the Wightman result for the time-covariant input. A positive bound of
this kind is an additional premise.

## 4. Transport of physical distributions

Use $M$ with (R), or replace it everywhere by $M^+$. Let $X_i$ be the
Cartesian flat functionals and $B_i$ their physical partners. Write
$W_a$ for Boston's distributions. Let $w_a$ multiply the factors
`fullWickPhase4D (canonicalWickPhaseInr θ)` and put
$p_i=\mathrm i^{\#\{\text{Cartesian time indices in }i\}}$.
Write $\mathcal P$ for the pullback from the native Schwartz convention
to that of $B$. The [exact formulas](AllReconstruction.lean) are

$$
 M_a(f)=\sum_i d_{ai} X_i(f),\qquad
 \mathcal P W_a = w_a\sum_i d_{ai}p_i B_i .
$$

For a selected named tensor component, the external factor is
$-\mathrm i$ per time index. It cancels $\mathrm i$ on the
corresponding Cartesian component. For a nontrivial change of
multiplet coordinates, dropping the factors would in general be wrong.

The proof [matches the holomorphic functions](AllKernels.lean) by
their ordered Wick tests, first as integrals, then pointwise.
Uniqueness extends equality throughout the full open difference tube.
The [boundary identity](AllBoundary.lean) holds on every joint Schwartz
test including arity zero. For positive arity it also yields convergence
of the original lifted kernel with arbitrary future imaginary
differences tending to zero, including tangential approaches. An
identity of limits on a single vertical path alone would not give
that statement.

Conversely the forward site maps express $p_i B_i$ as a finite
combination of $w_a^{-1}\mathcal P W_a$ on native basis words.
Hence the complex algebraic spans at every arity are equal. More
precisely [AllLinks.native_relations](AllLinks.lean) proves for any
finite list at the same length

$$
 \sum_a c_a M_a=0
 \quad\Longleftrightarrow\quad
 \sum_a c_a w_a^{-1}\mathcal P W_a=0 .
$$

Here zero on the left is tested on the whole joint compact domain.
The [general relation lemma](../../TensorOS/WordRelations.lean)
uses determination on the compact core and uniqueness of the tube
boundary. The equality of spans compares **physical functionals in
common coordinates**. It is not an identification of test spaces or
a bijection between lists of labels.

## 5. Physical states and fields

The [GNS comparison](GNS.md) identifies the canonical packet isometry
onto the whole OS Hilbert space and reconstructs the action of joint
packets on the native domain. With clustering it proves that the
unitaries on both physical and reflection spaces form a commuting
square, including the full Poincaré actions and both directions of
the correspondence for closed graphs.

## Limits of the conclusion

The comparison covers every sector of the specified system and all
finite mixed words. The reverse construction in [Lift](Lift.md) is a
range theorem for the four distinguished sets of tags. Realizing an
arbitrary larger system with prescribed extra loop observables is a
different problem. No construction of the observables of Yang–Mills,
verification of limiting bounds, gauge identification, or spectral
lower bound is supplied here.
