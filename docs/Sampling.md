# Two countable tests using reflected packets

In both theorems the Euclidean axioms apply to the entire hierarchy.
Only the additional estimates in this note use exclusively even orders.
All test functions have real Euclidean arguments. A test can have
complex values. A countable dictionary per order becomes a countable
family of component measurements if the species are countable.

| | Exact range test | Exact test of the OS II input bound |
|---|---|---|
| Hypothesis | [`SampleBound`](../TensorOS/CountableCriterion.lean) | [`DiagonalGrowth`](../TensorOS/RealDiagonalCriterion.lean) |
| Extra data | Reflected square of a complex linear combination | Reflected square of one normalized local packet |
| Constants | Separate for each nonempty word | Common across all lengths on each finite species set |
| Target parameters | Complex times, real spatial sites | Real configurations and a separation |
| Conclusion | Necessary and sufficient for a Wightman partner | Existence, uniqueness and the OS II coordinate bound |
| Relation to `OSGrowth` | Implied | Equivalent |

## Positive-time states

The reflected Hilbert space exists under E2. For a positive ordered
real configuration, concentration of packets gives a point state.
Under normalization and E1 the real density and the joint holomorphic
time trace $G$ exist by [qualitative continuation](Qualitative.md).
Continue the point state in the same Hilbert space to a vector
$V_i(x,z)$ when $0<\operatorname{Re}z_1<\dots<\operatorname{Re}z_n$.
With $\vee$ denoting reversal, the Gram formula is

$$
 \langle V_i(x,z), V_j(y,w)\rangle =
 (-1)^{N_0(i)} G_{i^\vee j}
 \big((x^\vee,y),(-\overline z^\vee,w)\big).
$$

Here $x,y$ enter only via their spatial components. The inner product
is conjugate linear in the first argument.
[ClockStates](../TensorOS/ClockStates.lean) proves this identity, including
mixed words, and agreement with the real states. The vacuum matrix
element equals the trace. [HolomorphicStates](../TensorOS/HolomorphicStates.lean)
proves strong holomorphy. The underlying Hilbert-valued lemma in
[GramAnalytic](../TensorOS/GramAnalytic.lean) uses projection to finite
spans and local uniform convergence.

For the construction, take a holomorphic disk path in the positive
ordered time domain through the desired target at an interior parameter
$w_*$. The path maps the real interpolation nodes to **real** times.
A suitably narrow logarithmic strip gives such a path even if the
imaginary parts of the target times are large. Its closed disk image is
compact. The mixed kernel on two such paths is bounded and holomorphic
in each unconjugated parameter. Apply the one-variable coefficient
estimate twice. If the bound on this kernel is $B$, the squared norm
of each vector coefficient is at most $4B$. The rational basis decays
geometrically on compact subdisks. Norm convergence, the Gram identity
and chart independence follow. See [DiskKernel](../TensorOS/DiskKernel.lean)
and [ClockDisk](../TensorOS/ClockDisk.lean).

## Exact per-word test

A common translation fixes the first spatial point at zero and a complex
time shift puts the first time at $1$. Choose $0<\delta\le1$ below all
successive real gaps and set $W=1+\|x\|+\|z\|+\delta^{-1}$. A polynomial
bound on $\|V_i(x,z)\|^2$ at these targets suffices for the entire time
trace by the vacuum amplitude estimate. Conversely a bound for the trace
of the reflected word bounds the squared norm by the Gram formula.
[`state_iff`](../TensorOS/StateGrowth.lean) proves the equivalence.
[SamplingSet](../TensorOS/SamplingSet.lean) fixes a countable dense set of
anchored targets. State continuity permits testing there.

For a target let $B_m,w_{mj}$ be the basis functions and weights of
[the disk interpolation](Newton.md). At truncation $N$ set

$$
 c_j=\sum_{m<N}B_m(w_*)w_{mj},\qquad
 \varepsilon_N=\frac{1}{(N+1)(1+(\sum_{j<N}|c_j|)^2)}.
$$

Replace each real node by a normalized smooth packet $f_j$ supported
within $\varepsilon_N$ of its configuration and strictly inside the
positive chamber. Form $f=\sum_{j<N}c_j f_j$ and let $Q_N$ be its
reflected test square. These tests depend only on the arity, target and
truncation. The real density is locally Lipschitz on a compact thickening
of the glued node configurations. Each Gram entry has error at most
$C\varepsilon_N$ there, so [DiskStability](../TensorOS/DiskStability.lean)
bounds the error of the quadratic expression by $C/(N+1)$.
[`Sampling.test_limit`](../TensorOS/FixedExperiments.lean) proves

$$ |S_{i^\vee i}(Q_N)|\longrightarrow\|V_i(x,z)\|^2. $$

The bound checked for each nonempty $i$ is the existence of natural
$C,M$ such that for every selected target, eventually in $N$,

$$ |S_{i^\vee i}(Q_N)|\le (C+1) W^M. $$

The starting truncation can vary with the target. The spare unit of
constant allows passage from the limiting bound to eventual inequalities.
Combining this equivalence with the [temporal and Laplace criteria](Laplace.md)
gives `sample_correspondence`.

## Uniform real test

Choose a second countable dense grid, this time of pairs $(x,\delta)$
with $0<\delta\le1$, $x_1^0\ge\delta$ and successive time gaps at least
$2\delta$. Set $L=1+\|x\|+\delta^{-1}$. For each target use ordinary
concentrating packets and their reflected test squares $P_k$.
[RealDiagonal](../TensorOS/RealDiagonal.lean) proves compactness, unit
integral and unit $L^1$ norm of these squares and convergence to the
absolute value of the reflected diagonal. The bound is

$$ |S_{i^\vee i}(P_k)| \le \big((C+1)(n L)^b\big)^{2n} $$

eventually in $k$ at every grid point. The natural constants $C,b$
must work for **all** $n>0$ and all component words over the chosen
finite set of species. By continuity this condition is equivalent to
[`ReflectedGrowth`](../TensorOS/ReflectedRate.lean), a bound of the same
form on real reflected values with a positive real constant.

Cauchy–Schwarz against the unit vacuum bounds the square of a real
ordered amplitude by this diagonal. [ReflectedCriterion](../TensorOS/ReflectedCriterion.lean)
absorbs the radius increase of the scheduled words and derives the
[arity-uniform estimate](Arity.md). Localization at length $2n$ gives
the real diagonal bound from the original OS II hypothesis. The
[quantitative rotation and flat-test argument](Growth.md) goes back
from the real test to the original factorial estimate. Under
`Basic` this gives an equivalence without clustering. It also permits
moving rational centers, unit-resolution readings and a finite
alphabet at each of an unbounded sequence of levels.

The analytic constructions use noncomputable choices. The
[integer calculation](../TensorOS/MeshCompute.lean) on supplied
tables requires no access to the analytic objects. In particular, the precision
required to form a stable extrapolation from approximate data is a
separate issue. The estimates above control a specified replacement of
exact point samples by exact smooth readings.
