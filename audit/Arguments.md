# Proof review and failure tests

This note checks the dependencies and estimates in the proof. It
distinguishes the two uses of analyticity, the two uses of a boundary
limit and the two directions of the correspondence.
The [contract](Contract.md) fixes signs and conventions.

## 1. Getting functions from functionals

**What is available at one order?** For a fixed finite alphabet of
species, all components up to a fixed order form a finite family.
Continuity in the induced topology bounds the functionals by a finite
maximum of ambient Schwartz seminorms. This is sufficient for
[localization](../TensorOS/OrderedRecovery.lean). It supplies no growth
law for this maximum as the cutoff order goes to infinity.

**One cut.** Translation converts the reflected Gram entry of shifts
$s,t$ into a function of $s+t$. The norms squared on an arithmetic
progression satisfy $a_j^2\le a_{j-1}a_{j+1}$. Any strict increase
forces a geometric lower bound or contradicts the same inequality
when the preceding term is zero. Fixed-order polynomial growth
excludes this. In particular a null packet remains null under shifts,
and a Gram entry with a null vector vanishes by Cauchy–Schwarz.
No division by a possibly zero norm is justified. In the Poisson
sums for the continued vector, pairing terms of total degree $j$
replaces the two parameters by $\bar z+z$ by the binomial theorem.
This gives the uniform half-plane norm bound. Convergence on positive
real parameters follows from the variance $t/N$ and norm continuity.
Testing the differences against unit vectors is important for norm
convergence away from the ray. See [OneGap](../TensorOS/OneGap.lean).

**Removing smearing.** In the [wave estimate](../TensorOS/WaveDecay.lean)
one of the whole-list or suffix translations detects the largest
frequency after one of four small rotations. Subtracting neighboring
suffixes recovers individual sites. The three spatial losses are
controlled by the reciprocal of the rotation sine. The chosen step
satisfies $e^{i\lambda h}=-1$. Thus a difference of the unmodulated
right cutoff gives $F_{j+1}(z)=-F_j(z+h)-F_j(z)$, so
$2F_j=-F_{j+1}-(F_j(z+h)-F_j(z))$. This is the sign that produces
small differences on the continued branch. The zero-frequency case
uses the low-frequency bound, never division by $\lambda$.
Reflected words have length at most $2n$. After $(2s+8)n$
iterations the $2sn$ positive powers leave $8n$ inverse powers,
integrable in dimension $4n$. Fourier inversion of the localized
distribution produces a continuous ordered density. It is essential
to localize before treating evaluations as Hilbert vectors.
The one-point case also follows directly from translation invariance.
At two points only the single interior cut is needed for time
continuation. Neither case tests the joint-variable argument.

**From ordered to flat.** On overlapping ordering charts the densities
give identical distributions on small compact tests by E1 and E3.
Continuity promotes this to pointwise equality. A time tie away from
coincidences can be moved into a strict chart, so no distribution
on that tie can be added. At distance $\delta\le1$ from a pair
collision, changing one event gives a zero jet. Use the Taylor bound
of order $2N$ and, independently, decay of order $2(k+N)$. Taking
their geometric mean pays both $\delta^{-N}$ and $(1+\|x\|)^N$,
leaving decay of order $k>4n$. This proves absolute integrability.
For the remaining difference of continuous functionals, take any
Hahn–Banach extension to ambient Schwartz space. Compact test
localization places its distributional support inside the diagonal
union. Flatness and cutoff approximation annihilate it there. The
arbitrary extension is used only for this support argument.
[FullDensity](../TensorOS/FullDensity.lean) uses no cluster or
arity hypothesis.

## 2. Which continuation and which order?

The [rational basis](../docs/Newton.md) has two independent uses.
For real nodes in $[0,1/8]$, the $m$th difference of a monic polynomial
of degree $m$ on a mesh of step $1/(8m)$ is $m!/(8m)^m$. Bounding
the difference by $2^m$ times the supremum gives the lower bound
$(16e)^{-m}$. The denominators of the finite product have modulus
at most one there. This is a lower bound on the maximizing node.
At $m=0$ the empty product is one. Triangular inversion gives a cost
at most $(96e)^m$, below $e^{8m}$. For a bounded disk trace the
contour computation instead gives cost at most two. The limit of
circles is for a **fixed** finite product. Uniform convergence to
modulus one over all degrees is unnecessary and would be suspect.

For $k$ marked gaps the median removes one mark and reflects both
halves. With child mark counts $i,j$ one has $i+j=2k-2$,
$i,j\le k$ and at least one strict inequality. At $k=1$ both are
zero. At $k=2$ one can still be two. Induction on strictly fewer
marks would fail. The mean of $2^i,2^j$ is at most
$3\cdot 2^k/4$. Squaring the coefficient at a cut costs four
times the product of child bounds. Real stencil weights conjugate
correctly on the left, and tensor reflection signs have modulus one.
[SharpBalance](../TensorOS/SharpBalance.lean) uses an induction on
depth with exponential bounds, valid even for vanishing coefficients.

At fixed depth only finitely many lengths are used. Depth chosen for
each prescribed exponential loss gives normal convergence inside
every smaller polydisk. This yields complex times with strictly
increasing real parts and continuous dependence on the spatial
positions. It does not control approach to the boundary. Joint real
analyticity at distinct events uses a further cross argument.
In its one-variable extension step the barrier
$\mathrm{Re}(z^2-2iz)$ is nonnegative on the diameter and at least
one on the upper unit semicircle. Its value at $i/128$ is
$2/128-1/128^2$. Therefore the degree loss is bounded by
$(8/7)^m$, since $8(2/128-1/128^2)<\log(8/7)$.
The factor $(5/8)^m$ then gives a summable $(5/7)^m$.
See [CrossCoefficients](../TensorOS/CrossCoefficients.lean).

For the uniform theorem let $M$ be the sum of the **original**
degrees. Repetition preserves the bound by $M$ on each entry,
not on their new sum. Depth
$\lceil4(k+2\log(M+5))\rceil$ makes
$2^k e^{-d/4}(M+5)^2\le1$. The average child arity is $n$ and
each child has arity at most $2n$, so the mean increase in
$n\log n$ is at most $n\log 2$ per cut. The exponent left on
$(M+5)$ is $8bn$. Splitting the geometric tail pays this degree
once in the sum, leaving a product of geometric series. Paying
degree $8bn$ in every variable would lose the linear order.
The resulting [temporal estimate](../docs/Arity.md) uses
$q=64b+16$. Integration of the $4n$-dimensional product
$\prod_j(1+x_j^2)^{-1}$ costs $\pi^{4n}$ and $8n$ powers.
For $n\ge1$, both $qn+1$ derivatives on the ray and the weight
$(q+8)n$ fit the square of order $(q+8)n$. The substitution
$t=u^2$ gives an extra $2u$ in the fundamental theorem of calculus.
The bound on the highest odd singularity loses two powers per step.
The factor $3^{qn+1}$ and the changes of norm fit a constant to
the power $n^2$. The input uses the sharper $n^n\le e^n n!$.

## 3. From time directions to the full tube

At first only purely temporal rays are available. Uniformity for a
fixed strict direction over nearby weakly ordered base heights allows
comparison via the sum of two directions. Neither equality of the
limits on these rays nor taking a diagonal sequence would alone
justify arbitrary directions in the spacetime tube.

For a spatial unit vector $d$, write $Vx=(d\cdot\mathbf x,0)$,
$Hx=(0,x^0d)$. In the Euclidean rotation equation pull back a
compact test by $y^0=u+qx^0$. Acting on the pulled-back test,
$L_{V-H}$ gives
$q^{-1}L_V-qL_H-D_{u,d}$, with
$D_{u,d}f=df[(0,u_jd)_j]$. The determinant contributes
$|q|^n$ to every term and cancels before continuation.
Multiplication by $q$ and substitution $q=-iz$ at $z=1$
changes $-q^2$ to $+1$ and $q$ on the component side to $-i$.
The affine term is linear in the heights and vanishes on rescaling
$u\mapsto su$ at the boundary. This recovers the weak boost equation
without differentiating $G$ in space.
[ScaleContinuation](../TensorOS/ScaleContinuation.lean) only needs
one open set at a time, depending on the test and strictly ordered
heights. The real parameter segment stays in the domain.

The boost ODE preserves simultaneous zeros for all polarizations
of one species word. Apply the temporal half-space constraints in
every boosted frame. A constant height of either sign forces total
momentum zero. A step in one time gap tests a suffix. A spacelike
or past suffix has negative energy in some frame, so the remaining
suffixes must be future causal. Weakly increasing steps are limits of
strict ones. Compact Fourier supports permit a finite subcover.
Only now use the canonical Fourier–Laplace transform of the
supported boundary and identify its temporal slices by uniqueness.
This is where the all-directions boundary theorem of TensorWightman
becomes available.

The independent covariance argument varies the boost parameter
and the time translation together. For imaginary parameter, conjugating
by $D$ gives a real proper rotation and real translation. Small
parameters preserve order locally. Holomorphic uniqueness along the
real parameter segment and then uniqueness on the Wick slice give
the law on the forward tube. For the extended atlas write
$z=Dx+iDy$ with $x,y$ real. A point in an overlap gives an ordered
Wick point $Dx$ in that overlap, since the strict cone inequalities
imply the time inequalities after each chart rotation. The overlap
is convex. Analytic uniqueness therefore glues the holomorphic germs.
This argument concerns real Euclidean rotations conjugated by $D$,
permutations and translations. It does not establish equality with
a maximal complex Lorentz domain.

For [locality](../TensorOS/Locality.lean) the adjacent real separation
is spacelike. If its spatial projection in direction $d$ has modulus
greater than its time component, choose the sign of a small rotation
to make the induced imaginary gap strictly future. All other gaps
are initially strict. The common chart is continuous across the face.
With the other heights fixed first shrink the adjacent height.
Compactness gives the comparison of integrals. Then shrink the other
heights. This iterated limit can be tangential to the cone. The
full tube result above, rather than the original fixed-ray estimate,
is required here.

## 4. The reverse map and the interfaces

At the real ordered points the reflected kernel has a physical Gram
representation. For the forward physical comparison, the phases in the
[contract](Contract.md) and that Gram identity give an isometry on
the algebraic span. Totality on **both** sides is required. On the
packet side, integrate point states on compact supports, then approximate
arbitrary supported Schwartz packets by cutoffs preserving support.
On the physical side the reflected samples in TensorWightman are total.
These facts give [unitarity](../TensorOS/OSUnitary.lean) and
uniqueness on the whole completion. They do not identify two arbitrary
noncyclic enlargements.

In reverse, a closed packet support need not stay uniformly off a wall
at infinity. Use compact truncations for the vector integrals and
absolute integrability for the double Gram integral, passing to the
limit in the quadratic forms. For E4 the proof first obtains a strong
limit of time translates from the norm of their differences, then
uses spatial unitarity to compare with a fixed approximant. Rotating a
large spatial displacement by one of six fixed rotations gives large
positive time and large spatial norm together. For the integral, the
[sector estimate](../TensorOS/SectorBound.lean) must use the
**untranslated** position in the numerator. A polynomial in the
translation itself would not supply an integrable majorant independent
of the translation. The small-distance denominator concerns the
translated configuration. The flat product condition is used here.

The [Laplace estimate](../TensorOS/LaplaceCriterion.lean) concerns
all ambient Schwartz representatives agreeing on the closed suffix
cone with the first dual momentum zero. Existence of representatives
is proved by integrating smooth damped packets on compact ordered
supports. For sufficiency extend the functional on pairs $(f,g)$
by a bound depending only on $g$. Taking $g=0$ kills the whole
first axis. Taking $f=0$ forces the resulting functional to annihilate
the kernel of restriction. For necessity first use translation
invariance to get genuine evaluation in the total momentum, which
excludes transverse derivatives of a point mass. In the other
variables the product of closed cones is the closure of its interior,
so pointwise vanishing implies vanishing of all jets. Merely knowing
support in the complete cone, including the zero first momentum,
would not suffice. This explains the order of the two steps.
See the [literature comparison](Literature.md) for the distinctions
from the OS II topology.

On the physical side uniqueness is equality of distributions on the
entire joint Schwartz space. On the Euclidean side it is equality on
the flat subspace. The analytic kernels are compared on their open
domains. Every noncoincident real Wick point belongs to the atlas,
so an integral against a flat test cannot depend on a representative
outside it. None of these conclusions implies extensional equality of
arbitrary total functions on the entire complex space.

## 5. Side results worth keeping separate

* In [the single-step test](../TensorOS/GridGap.lean) the diagonal
  inequalities cover the entire selected family. Density extends
  them to single packets. For a finite sum of centered packets
  use single-packet bounds and the triangle inequality to bound
  the rescaled norm square at $ks/2$. Acceleration is excluded by
  log convexity as in section 1. This gives the matrix inequality.
  Null denominators give zero numerator. In the vacuum-only case
  the ratio supremum vanishes and the energy convention gives
  infinity. Spectral interpretation needs membership in the
  reconstruction range. At mass zero one cannot deduce E4 simply
  from contraction.
* [Integer determination](../TensorOS/GermCode.lean) is exact.
  Equal floors for each of the two parts imply reading difference
  at most twice the mesh. On each ray the mesh and the probe
  radius are of order $t^{k+1}$. After division by any fixed
  Taylor order $t^m$ they tend to zero. An infinite subsequence
  on **each** ray suffices even when there is no common
  subsequence. Fixed precision or finitely many rays would leave
  a different question.
* The per-word [sample test](../TensorOS/CountableCriterion.lean)
  uses coherent complex combinations of real packets with increasing
  precision. Entrywise errors of size $\varepsilon$ can be amplified
  by $(\sum |c_j|)^2$. The prescribed radii absorb this factor.
  Plain reflected squares at real points have a different role in
  the arity-uniform theorem. The rate in word length cannot be
  inferred from a list of unrelated finite-order bounds.
