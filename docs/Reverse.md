# Wightman to Euclidean reconstruction

Take a hierarchy $B$ satisfying the TensorWightman distributional axioms.
There is no input growth bound across arities. The target is a continuous
functional on **all** flat Schwartz tests for every component word, with
the [Euclidean axioms](Statement.md) and a full Wick pairing. Point values
only in the positive ordered chamber would leave part of this target open.

## Constructing the distributions

[SchwingerView](../TensorOS/SchwingerView.lean) evaluates the
TensorWightman Schwinger function on lists of basis labels, in the
time-first convention. It supplies the ordered trace, permutation
symmetry and translations. To prove rotation covariance, work first
with arbitrary polarizations. This avoids converting a product of
basis expansions repeatedly. Establish the identity for rotations in
time-space planes and for spatial rotations. [PlaneGeneration](../TensorOS/PlaneGeneration.lean)
proves the generation statement in four dimensions by successively
aligning coordinate axes and using determinant one.
[PointCovariance](../TensorOS/PointCovariance.lean) then gives the
component transformation law.

Each distinct configuration can be moved into a strictly ordered
chart with controlled gaps. The canonical spectral kernel bounds that
chart. The finite set of possible word components allows one bound
for each word across all the charts. The resulting function has
polynomial growth in position and inverse distance to coincidence.
The [flat-test estimate](FullPairing.md) proves absolute integrability
and continuity of the resulting functional, `Reverse.construct`.
[ReverseSymmetry](../TensorOS/ReverseSymmetry.lean) establishes
normalization, E1, E3 and the complete analytic pairing.

## Reflection positivity

At real ordered positive times the point kernel is a Gram matrix of
physical vectors obtained by Euclidean evolution. The Wick phase in
the left vector contributes the time-index sign under reflection.
The packet identity is more delicate for a general Schwartz test
whose support need not stay a uniform distance from a chamber wall
at infinity.

[WeightedStates](../TensorOS/WeightedStates.lean) and
[ReversePositivity](../TensorOS/ReversePositivity.lean) first integrate
the vectors over compact balls. On each ball there is a genuine
Bochner integral. The inner product of two such integrals is the integral
of the scalar kernel on a product of balls. The absolute majorant for
the scalar integral follows from the **joined** flat test and the
measure-preserving change of variables reversing and reflecting the
left block. Dominated convergence removes the balls for each scalar
entry. Finite matrix positivity passes to the limit. This avoids an
unproved global Bochner integrability hypothesis for the point vectors.
E2 and the time-reflection reality identity follow.

## Clustering in every direction required by E4

The proof has three separate limits.

1. **Simultaneous escape.** The reflected inner product between two
   copies of a word translated by positive times $s,t$ is a diagonal
   function of $s+t$. Positivity and contraction make it nonincreasing
   and nonnegative. The norm-square formula for differences of these
   vectors gives a strong limit along any sequence going to infinity
   ([StrongTime](../TensorOS/StrongTime.lean)). The spatial action is
   unitary. Approximation of the strong limit by a fixed state permits
   the use of ordinary spatial clustering with a fixed time separation.
   [MixedDecay](../TensorOS/MixedDecay.lean) and
   [MovingStates](../TensorOS/MovingStates.lean) obtain factorization
   when the time and the spatial distances both go to infinity.
2. **Integration in a sector.** In the sector $\|t\|_\infty\le2t^0$,
   sort the times in each block. Ties have measure zero. Reflect the
   first block and move both blocks into positive time by controlled
   shifts. The pointwise limit from the first step now applies to
   sufficiently large translations. The key
   [sector bound](../TensorOS/SectorBound.lean) is
   $$
     |S_{ij}(x,y+t)|\le C\left(\frac{1+\|(x,y)\|}{\delta}\right)^N
   $$
   where $0<\delta\le1$ bounds the pairwise distances in the **translated**
   configuration from below. Its numerator only involves the
   untranslated positions. In the near case the translation is itself
   controlled by the positions. In the far case Cauchy–Schwarz on the
   two reflected states removes it. The translated joint flatness
   handles small cross distances, while ordinary decay controls
   infinity. [SectorLimit](../TensorOS/SectorLimit.lean) applies dominated
   convergence for the full joint pairing.
3. **All spatial displacements.** A largest spatial component and its
   sign select one of six fixed time-space rotations by angles of
   magnitude $\pi/4$. The rotated displacement is in the sector and
   both parts escape. The tests and both component words must rotate
   as well. The [finite rotation sum](../TensorOS/RotateLimit.lean)
   and [six-sector cover](../TensorOS/SixSectors.lean) permit a common
   radius for the original E4 statement. The final theorem is
   [`Reverse.cluster`](../TensorOS/ReverseCluster.lean).

## Inverse property

A Wightman boundary fixes the kernel on the ordered Wick chamber.
Real analytic continuation across noncoincident configurations and
flat testing identify all the Schwinger functionals. This proves
[`FullBoundary.left_unique`](../TensorOS/TraceRigidity.lean).
The converse uniqueness of the Wightman boundary uses the holomorphic
tube. Together these yield [`tensor_os_reverse` and `wickEquiv`](../TensorOS/Correspondence.lean),
and then the purely Euclidean range description
[`tensorEquiv`](../TensorOS/LaplaceEquivalence.lean).
