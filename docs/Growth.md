# Testing factorial growth with finite tables of integers

Suppose the Euclidean hierarchy satisfies [Basic](Statement.md). This
includes continuity on joint flat Schwartz tests, vacuum normalization,
E1, E2 and E3. The result here requires neither E4 nor a Wightman partner.
It concerns the **growth assumption itself**. The exact test for
existence of a Wightman partner is a [separate result](Laplace.md).

## An explicit formulation

Fix a finite set $T$ of species and use all their tensor components.
At level $k=0,1,\ldots$ put $q=k+1$. Make one list as follows.

1. Take every length $1\le n\le q$ and every polarized word $i$ of
   length $n$ on $T$.
2. Take every $x\in(\mathbb R^4)^n$ and $0<d\le1$ for which **all**
   coordinates, including $d$, have the form $j/q$ with integer
   $|j|\le q^2$. Keep $x_\ell^0\ge d$ and
   $x_\ell^0+2d\le x_m^0$ whenever $\ell<m$.
3. Put $w=n(1+\|x\|_\infty+1/d)$. Choose a smooth packet $f$ with
   integral and $L^1$ norm both one, supported in the closed sup ball of
   radius $\min(d/2,1/q)$ around $x$. Use the same choice for every
   theory and word of this length. One [standard choice](../TensorOS/FixedProbes.lean)
   normalizes a smooth bump with inner radius half its outer radius.
4. Take the reflected test square of the packet. The first block is
   time reflected, conjugated and reversed. The sign from the time
   indices disappears in the modulus. Enter the three integers

$$
  \left(n,\ \lceil w\rceil,\;
  v=\min\{k,\lfloor |S_{i^\vee i}(\theta f^*\otimes f)|\rfloor\}\right).
$$

The list is finite by [entries_finite](../TensorOS/FiniteLevels.lean).
Only **even** orders enter this extra test. The axioms still test
the entire mixed hierarchy. Equal triples can be merged.

Define $a_k(T)$ to be the least natural number $a$ such that every
row $(n,u,v)$ in the list satisfies

$$ v\le (a u^a)^{2n}. $$

The search can stop at $k$. If there are no rows, $a_k(T)=0$.
[MeshCompute](../TensorOS/MeshCompute.lean) implements the integer
calculation and proves its correctness for any complete list of rows.
For example, applying `scan` to $[(1,3,9),(1,3,10)]$ with cutoff $12$
returns $2$. These two synthetic arithmetic inputs only illustrate
the jump past $9$ at $a=1$. [Endpoints](../audit/Endpoints.lean)
exercises the code by reduction.

## Theorem

Under the assumptions above,

$$
 \begin{aligned}
 &\text{OS II factorial growth on all joint flat tests}\\
 &\quad\Longleftrightarrow\quad
    \forall T\text{ finite},\quad\sup_k a_k(T)<\infty\\
 &\quad\Longleftrightarrow\quad
    \forall T\text{ finite},\quad\liminf_{k\to\infty}a_k(T)<\infty .
 \end{aligned}
$$

The last line means that for each $T$ some fixed bound works at
arbitrarily large levels. Equivalently, **failure** is witnessed by
one finite $T$ for which $a_k(T)$ tends to infinity along the entire
sequence. The Lean statements use boundedness and convergence to
infinity directly. See [GrowthScores](../TensorOS/GrowthScores.lean)
and [MeshCriterion](../TensorOS/MeshCriterion.lean).

* The cap $k$ may be replaced by any natural sequence $h(k)$ tending
  to infinity. Use $h(k)$ as the search cutoff. There is no monotonicity
  hypothesis. The same conclusions hold for any fixed family of packets
  meeting the support and normalization requirements.
* Changing each digit by at most $D_T$ changes the score by at most
  $D_T$ at every level. The caps may differ. This is a deterministic
  uniform absolute error hypothesis. It supplies no probabilistic
  guarantee for a noise model. See [score_stable](../TensorOS/MeshScore.lean)
  and [perturbed_scores_iff](../TensorOS/GrowthScores.lean).
* Adding E4 gives the quantitative Wightman conclusion by
  [tensor_os_levels](../TensorOS/MeshCriterion.lean). The scalar
  [production comparison](../comparison/ScalarProduction.lean)
  proves `scalar_production_mesh_iff` on the external OS II input
  record, including its vacuum convention.

The finite computation begins with the integer rows. It does not
evaluate an arbitrary distribution or decide a real comparison at
an integer threshold. Each level still requires many measurements,
and the characterization uses unbounded levels. In particular, this
does not claim reconstruction from one finite data set or from the
scores alone. Compare [determination by shrinking errors](Germs.md).

## Proof and quantitative losses

The following conditions are equivalent. Constants are allowed to
change at each step and depend on $T$, **never** on length, polarization
or position. All estimates concern $n>0$. For $n=0$ the value is fixed
by normalization.

| Condition | Lean declaration |
|---|---|
| Factorial bound using coordinate derivatives and one common weight | [OriginalGrowth](../TensorOS/OriginalGrowth.lean) |
| Exponential times factorial bound using a square family of Fréchet seminorms | [OSGrowth](../TensorOS/OrderedRecovery.lean) via [originalGrowth_iff](../TensorOS/OriginalGrowth.lean) |
| Global estimate away from coincidences | [DensityGrowth](../TensorOS/DensityGrowth.lean) |
| Estimate of a real reflected point norm squared | [ReflectedGrowth](../TensorOS/ReflectedRate.lean) |
| Estimate with an $L^1$ cost for every compact packet near a target | [LocalPacketGrowth](../TensorOS/LocalPacketGrowth.lean) |
| Estimate on one dense set of targets, at every or arbitrarily high resolution | [UniformReadings and FrequentReadings](../TensorOS/ReadingGrowth.lean) |
| Unit-resolution readings at fixed centers | [IntegerGrowth](../TensorOS/IntegerGrowth.lean) |
| One capped reading per word and moving target at each level | [AllLevels and CofinalLevels](../TensorOS/FiniteLevels.lean) |

### From factorial growth to arbitrary packets

[Localization](LocalizationPlan.md) applied to the reflected word of
length $2n$ bounds the recovered real value at
$(\theta x^\vee,x)$ by $(C w^b)^{2n}$. Here $x,d$ satisfy the same
inequalities as in step 2 without a lattice restriction. Real powers
of $n!$ and factors exponential in $n$ can be absorbed by increasing
$C$ and $b$. The [packet estimate](../TensorOS/PacketEstimate.lean)
integrates the point states in the reflected Hilbert space. For every
complex smooth joint packet $f$ supported within $d/2$ of $x$,

$$
 |S_{i^\vee i}(\theta f^*\otimes f)|
 \le (C' w^b)^{2n}\|f\|_1^2.
$$

Indeed the support stays in the positive ordered chamber, with
spacing parameter $d/2$, and the new weight is at most $2w$.
No packet derivative enters the cost. Taking normalized packets on
the mesh and increasing the constant to an integer gives all levels
with common constants. Saturation can only decrease the digits.

### From cofinal levels to the reflected estimate

For an arbitrary real target round every coordinate, including $d$,
down to the nearest multiple of $1/q$. If $u+2d\le v$ then
$\lfloor qu\rfloor+2\lfloor qd\rfloor\le\lfloor qv\rfloor$.
The rounded separation is eventually positive, the box cutoff is
eventually immaterial, and the target remains admissible even at a
wall. [MeshLimits](../TensorOS/MeshLimits.lean) proves that the
moving squares concentrate at the desired reflected configuration.
Their exact readings converge by continuity of the ordered density.

On this one convergent sequence, a cap tending to infinity is eventually
inactive. Use $\lceil w\rceil\le 2w$ and absorb the unit rounding error
in the common constant before passing to the limit along good levels.
The same levels accommodate the fixed length for all sufficiently large
$k$. This gives the reflected estimate at every target. One does not
need a simultaneous rate for removal of the caps. The related
[fixed-center test](Sampling.md) instead holds the center fixed while
the packet shrinks and then uses density of a countable set.

### The cost of rotation

For $N=n^2$ list all ordered differences of a configuration, including
zero differences. For each nonzero difference $v$, fix a coordinate where $|v_j|$ is maximal. At most one integer
value of $u_j$ can satisfy
$2|u\cdot v|<\|v\|_\infty$ on a line of the grid $\{0,\ldots,N\}^4$.
There are at most $N(N+1)^3$ bad points in the union. Rotating one
remaining $u$ to the time axis by proper plane rotations yields

$$ \|v\|_\infty\le 8n^2 |(Uv)^0| $$

for every listed $v$. The estimate uses $|(Uu)^0|\le 4N$ and does
not divide by $\|u\|$. For $n=1$ the order constraint is vacuous.
See [AxisGrid](../TensorOS/AxisGrid.lean) and
[QuantitativeOrder](../TensorOS/QuantitativeOrder.lean).

Let the original distinct points have minimum distance at least
$0<\delta\le1$ in the sup norm. Rotate and sort to obtain $y$.
Translate all times by $1+\|y\|_\infty$ and take $d=\delta/(16n^2)$.
[SafeChart](../TensorOS/SafeChart.lean) gives
$w\le 24 n^3 (1+\|x\|_\infty)/\delta$ at the translated point.
Cauchy–Schwarz against the unit vacuum takes a square root. The
permutation and rotation back to the original word use at most
$(4^m)^n$ terms, where $m$ bounds the ranks on $T$. Thus for the
full noncoincident density $A_i$,

$$
 |A_i(x)|\le (D n^a)^n
   \left(\frac{1+\|x\|_\infty}{\delta}\right)^{bn},
 \qquad D=4^m C\,24^b,\qquad a=3b.
$$

### Back to joint test functions

Choose $\delta$ to be the minimum of $1$ and the distances between
distinct sites, with value $1$ for a single site. Put $N=nb$, $l=8n$,
$s=2(8+b)$. Taylor's estimate of order $2N$ towards a nearest
collision and the decay estimate of order $2(l+N)$ imply

$$
 (1+\|x\|_\infty)^{l+N}|f(x)|
 \le 2(2^s)^n P_{ns}(f)\,\delta^N .
$$

Here $P_j$ is the maximum of the Schwartz seminorms with both indices
at most $j$. Multiply the two estimates and take a square root.
The jet sum has at most $2N+1\le2^{ns}$ terms. The weight conversion
costs at most $2^{2(l+N)}$. [UniformFlatTests](../TensorOS/UniformFlatTests.lean)
and [DensityEstimate](../TensorOS/DensityEstimate.lean) integrate
the remaining decay against the product majorant
$\prod_{\ell=1}^{4n}(1+x_\ell^2)^{-1}$ and give

$$
 |S_i(f)|\le
 2\left[D(5e)^a\,2^s\pi^4\right]^n(n!)^a P_{ns}(f).
$$

This uses the qualitative [full density identity](FullPairing.md)
before the quantitative reconstruction. The final conversion to
coordinate seminorms is [independent of the new mesh](Arity.md).

### Why a single score works

Any two natural constants $C,b$ may be replaced by $a=\max(C,b)$
since the integer weight is at least one. A cap $h$ always passes
at $a=h$. For every row and $D\ge0$ integral,

$$ (a u^a)^{2n}+D\le ((a+D)u^{a+D})^{2n}. $$

This follows by expanding a nonnegative power and using $2n\ge1$.
Apply the inequality in both directions to compare noisy tables.
If the failure assertion were false, every finite alphabet would
have a bounded subsequence of scores. This is exactly the cofinal
criterion already proved. No exchange of a limit with a supremum
over the growing tables is involved.
