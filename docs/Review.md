# Reading the proof

The [preprint](../paper.pdf) gives the arguments and a
[linked index](../paper/map.md) of the Lean declarations. The
[mathematical audit](../audit/README.md) explains how the hypotheses
and estimates were checked within this project. This guide identifies
places where the precise statement affects the interpretation.

## From Euclidean data to fields

1. **Check the domain and the signs in §2.** Use mixed words, including
   an odd number of time indices. A joint Schwartz test must be flat
   along each coincidence diagonal. The [conventions](../audit/Contract.md)
   and [examples](../audit/Conventions.lean) give a direct way to
   check the phases, the reflection and the order of the indices.
2. **Distinguish the estimates in §§3–5 and 11.** The OS II bound
   suffices for reconstruction. The [integer scores](Growth.md#theorem)
   characterize that bound. For every finite set of species, the same
   constant must work at all resolutions. Each table is finite, and
   its cap tends to infinity with resolution. The [Laplace restriction
   bound](Laplace.md) instead uses a separate estimate for each word
   and characterizes the exact range. Compare the implications in
   [Endpoints.lean](../audit/Endpoints.lean).
3. **Trace the two uses of analyticity in §§6–9.** Follow the loss
   at a median gap through [rational interpolation](Newton.md). Then
   check the phase of the infinitesimal boost and where the
   [spectral condition](TimeBoundary.md) is obtained. The
   [proof review](../audit/Arguments.md) explains the order of the
   arguments and the separate boundary limits.
4. **Check what the reverse theorem recovers in §§10–14.** Compare
   [full pairing](FullPairing.md) with [state reconstruction](Hilbert.md).
   The [point](Points.md), [compact](Compact.md) and [real multiplet](Cartesian.md)
   formulations need their own extension or conversion arguments.

## Comparing the two constructions

In §§15–17 the example and the comparison answer different questions.
For the [products of independent massless fields](Gaussian.md) the
optimal exponent of the factorial is $p/4$ in the stated separated
test norm. The cutoff $p\leq 8$ comes from fixing this exponent at
two. The [cost of changing channels](../audit/aperanton/Lift.md#arbitrary-finite-combinations-of-physical-words)
also includes the channel constants.

For [Aperanton](../audit/aperanton/README.md), first trace the
time-reflection identity (R) through the projection and the
zero-time slab limit. Then check the [unitary identification](../audit/aperanton/GNS.md)
on the prescribed packet map. Vacuum and time preservation alone
would allow other isometries. The comparison of closed field operators
uses the common generated domain.

The [scalar check](../comparison/README.md) in §18 specializes the
tensor result to one rank-zero field. The [verification reports](../verification/README.md)
and [optional replay](../audit/aperanton/README.md#reproduction) cover
different, overlapping sets of theorems. The [literature review](../audit/Literature.md)
explains the relation to earlier results.

## Separate questions

* Equality with the specific scalar constructor on the full permuted
  extended tube reduces to an identity in
  [ScalarReverse](../comparison/ScalarReverse.lean). A proof internal
  to this development would need to address the full orbit and the
  choice of common translation. Importing an upstream reverse theorem
  would introduce a different dependency.
* Changing the spacetime dimension requires generalizing
  TensorWightman, the geometric estimates and the rotation and
  clustering arguments. Matching the three-dimensional scalar
  specification gives no automatic result in other dimensions.
* Spinors, graded locality, gauge constraints and the existence of
  interacting Yang–Mills data lie outside the stated theorem.
