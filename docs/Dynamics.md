# The semigroup on the reflection completion

The [packet comparison](Hilbert.md) identifies a reconstructed Hilbert
space. There is also an intrinsic time evolution **before** taking a
tempered boundary. This note gives the link between the two and the
precise family of single-vector tests that can be used.

## From packets to all states

Write $E$ for the reflection completion, $\Omega$ for the empty
packet and $L_s$ for translation by $s\ge0$ into positive Euclidean
time. The following results use reflected positivity and translation
invariance. Normalization is needed to subtract a unit vacuum.

* The estimate on finite sums gives a well-defined contraction on
  equivalence classes, then a unique bounded linear map on $E$.
  [TimeEvolution](../TensorOS/TimeEvolution.lean) proves the action on
  every packet. Values of a total Lean function at negative parameters
  are outside these semigroup assertions.
* [TimeLaws](../TensorOS/TimeLaws.lean) proves composition, identity,
  symmetry, positivity, invariance of the vacuum, commutation with
  spatial translations and the action on point vectors. In particular
  $L_s=L_{s/2}^*L_{s/2}$. [TimeContinuity](../TensorOS/TimeContinuity.lean)
  proves strong continuity for the time and space actions.
* [TimeLimits](../TensorOS/TimeLimits.lean) proves
  $Fv=\lim_{s\to\infty}L_s v$ in norm. For a vector $v$ the squared
  distance between $L_s v$ and $L_t v$ is the sum of two diagonal
  values minus twice the value at the midpoint. These three values
  share a limit by monotonicity. $F$ is a self-adjoint idempotent.
  For **any one** $s>0$ its range is the fixed space of $L_s$.
* With basic data, [FixedProjection](../TensorOS/FixedProjection.lean)
  identifies E4 with $F=P_\Omega$, the rank-one projection on the
  normalized vacuum. The proof uses the full spatial cluster argument
  in [Threshold](Threshold.md). In general the two projections must
  be distinguished.

For an intertwining isometry the corresponding fixed-space and rate
conditions transfer on its **range**. The
[physical heat theorem](../TensorOS/TimeIntertwining.lean) uses the
unitary of [Hilbert](Hilbert.md). It identifies $L_s$ on every vector
with the physical heat operator $e^{-sH}$ under a full pairing and
the Wightman assumptions. The [multichannel comparison](../audit/aperanton/GNS.md)
requires a separate proof of surjectivity for all channels.

## Testing with one vector at a time

For $s>0$ put

$$
 D(v,t)=\|L_{t/2}(I-P_\Omega)v\|^2,\qquad d=e^{-s\mu}.
$$

Consider a total family $\mathcal V$, meaning that its **linear span**
is dense. No assumption that the family is itself closed under addition
is needed.

1. Under basic assumptions, E4 holds exactly when
   $\inf_{k\ge0}D(v,ks)=0$ for each $v\in\mathcal V$. The infimum is
   $\|(F-P_\Omega)v\|^2$. Use continuity of $F-P_\Omega$.
2. Suppose the family is also stable under $L_{ks/2}$ for integral
   $k\ge0$. Then $D(v,s)\le dD(v,0)$ on that family is equivalent to
   the same bound on **all** vectors. Iterate on the selected vectors.
   For each finite linear combination the triangle inequality gives
   boundedness of $d^{-k}D(v,ks)$. Log convexity then rules out any
   strict increase. Use density to conclude. See
   [TimeNorm](../TensorOS/TimeNorm.lean).
3. For a single $s$, the condition in 2 is equivalent to
   [GridGap](../TensorOS/GridGap.lean). In particular take all
   [positive ordered points](../TensorOS/PointSpectrum.lean) or all
   [compact real slab chains](../TensorOS/SlabSpectrum.lean). These
   families are stable and total. In the clustered physical case the
   equivalent spectral statement for $\mu\ge0$ is that $(0,\mu)$
   carries no spectrum of the Hamiltonian. A state at $\mu$ is
   allowed.

An arbitrary thinning of such a family need not retain shift
stability. [The shrinking scan](Scan.md) proves a different test by
combining an exponential rate at increasing lags with real
analyticity of the vector map.
