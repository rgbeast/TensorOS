# Clustering and the sharp energy threshold

Work in the [Euclidean conventions](Statement.md). For a positive-time
packet $a$, let $m(a)$ be its expectation and $a_s$ its translate through
Euclidean time $s\ge0$. If $K$ is the reflected form, put

$$
 C_s(a,b)=K(a,b_s)-\overline{m(a)}m(b).
$$

[`connected`](../TensorOS/PacketGap.lean) is this joint expression.
In the reflected Hilbert space it is a Gram expression after subtracting
the vacuum component. [PacketGrid](../TensorOS/PacketGrid.lean) chooses
a countable dense set of compactly supported positive-time tests at each
order, common to all labels and all theories. A **selected** packet uses
one of these tests. Fix a time step $s>0$.

## Replacing spatial clustering

Under `Basic S` the E4 axiom is equivalent to `TimeSmall S s`,

$$
 \forall a\text{ selected},\quad
 \forall j\ge0,\quad\exists k\ge0,\qquad
 \operatorname{Re}C_{ks}(a,a)<\frac{1}{j+1}.
$$

For the forward implication the proof rotates the time axis into a sector
with simultaneous spatial and temporal escape. This uses the same
[sector estimates](Reverse.md) as reverse reconstruction, applied to
the real Euclidean density. For the converse, the large-time limits of
translated states are strong limits. The selected packets separate the
vacuum-subtracted limiting vectors. Moving half a time shift across a
Gram entry identifies these limits as vacuum multiples. Unitarity of
the spatial action gives the mixed escape estimate. The sector argument
returns E4. See [TimeCluster](../TensorOS/TimeCluster.lean),
[TimeVacuum](../TensorOS/TimeVacuum.lean) and
[ClusterCriterion](../TensorOS/ClusterCriterion.lean).

## A single diagonal step suffices

For real $\mu$, set $d=e^{-s\mu}$. [`GridGap S s μ`](../TensorOS/GridGap.lean)
is the family of inequalities

$$
 \operatorname{Re}C_s(a,a)\le d\,\operatorname{Re}C_0(a,a)
 \qquad(a\text{ selected}).
$$

Continuity extends the inequalities to every single packet. It takes
a further argument to conclude positivity of the **matrix**
$d C_0-C_s$ on arbitrary finite lists, since these packets can have
different arities and labels.

Iterate the diagonal inequality on shifted packets. For a finite linear
combination of centered vectors, let $b_k$ be the squared norm after
translation by $ks/2$, divided by $d^k$. The Hankel identity and
Cauchy–Schwarz give $b_k^2\le b_{k-1}b_{k+1}$. Single-packet bounds
give a uniform or polynomial majorant for the finite combination. A
nonnegative log-convex sequence with a polynomial majorant cannot
increase. In particular $b_1\le b_0$, which is the full matrix
inequality. The same reasoning covers a packet-dependent polynomial
bound on $\operatorname{Re}C_{ks}(a,a)/d^k$ for $k\ge1$.
See [DiscretePackets](../TensorOS/DiscretePackets.lean),
[MatrixRecovery](../TensorOS/MatrixRecovery.lean) and
[GridGap](../TensorOS/GridGap.lean).

For $\mu>0$ the iteration also implies `TimeSmall`. Consequently
[`gap_correspondence`](../TensorOS/GappedReconstruction.lean) gives

$$
 \mathrm{Basic}(S)\land\mathrm{SampleBound}(S)\land
 \mathrm{GridGap}(S,s,\mu)
 \quad\Longleftrightarrow\quad
 \exists!\, B\text{ paired with }S\text{ satisfying Wightman and }
 \mathbf 1_{(0,\mu)}(H)=0 .
$$

The left side needs no separate E4 assumption. Spectral identification
uses the [packet unitary](Hilbert.md) and the single-step heat criterion
in TensorWightman.

## Endpoint and independence of the time step

Define

$$
 q_s=\sup\!\left(\{0\}\cup
   \left\{\frac{\operatorname{Re} C_s(a,a)}
                     {\operatorname{Re} C_0(a,a)}:
                a\text{ selected}\right\}\right),
 \qquad m_s=-\frac{\log q_s}{s}.
$$

A zero denominator gives ratio zero, and $m_s=+\infty$ when $q_s=0$.
[GapRatio](../TensorOS/GapRatio.lean) proves $0\le q_s\le1$.
[`Threshold.independent`](../TensorOS/ChangeStep.lean) gives
$m_s=m_t$ for all $s,t>0$ under `Basic S` alone. Compare $kt$ with
$\lfloor kt/s\rfloor s$ using monotonicity. The leftover fraction of a
step contributes a bounded factor, which is harmless in the polynomial
tail criterion. Reversing the two steps proves equality.

On the reconstruction range, [`Threshold.in_model`](../TensorOS/EnergyThreshold.lean)
identifies the common number by the equivalence
$\mu\le m_s\Longleftrightarrow \mathbf 1_{(0,\mu)}(H)=0$ for
$\mu\ge0$ in every representing model. The interval is open. A
spectral point at its upper endpoint is allowed. The vacuum-only
case is covered. For a specific spin-2 cut and the sharp factor $1/2$,
see the [optional application](../applications/README.md).

## Countable questions and measurability

If the species set is countable,
[`Reduction.checks_iff`](../TensorOS/CountableAxioms.lean) selects a
single countable family of finite questions equivalent to `Basic` among
the continuous flat-test functionals. The proof encodes whether a
functional maps a basic test neighborhood inside a basic complex
neighborhood. The resulting countably based topology on hierarchies
makes every evaluation continuous. Each individual violation is open,
so a countable subcover of the union suffices. Positivity can be tested
with rational real and imaginary parts of coefficients. This is an
existence proof of a selection, with no effective enumeration claimed.

Together with [the range test](Sampling.md) and the step conditions this
gives countably many observations for the full and gapped ranges.
For countable species the admissible range and the gapped subrange
are measurable in families with measurable evaluations. See
[MeasurableRange](../TensorOS/MeasurableRange.lean) and
[MeasurableThreshold](../TensorOS/MeasurableThreshold.lean).
For arbitrary species the [inversion limits](Laplace.md) already give
[`measurableTensorEquiv`](../TensorOS/MeasurableEquivalence.lean)
between the two ranges with their evaluation sigma algebras.
