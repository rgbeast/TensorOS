# Joint continuation of the time gaps

For each positive extra time gap use the Cayley coordinate
$z=(1+w)/(1-w)$, with $|w|<1$. The physical input is one bounded
holomorphic variable at each reflection cut. The conclusion is a
single function holomorphic in **all** the extra gaps on the product of
right half-planes. The proof builds it from values at real configurations.

## The one-variable expansion

The disk interpolant uses rational functions of Takenaka–Malmquist type.
Write

$$
 b_a(w)=\frac{w-a}{1-aw},\qquad
 P_m(w)=\prod_{j<m} b_{a_j}(w),\qquad
 B_m(w)=P_m(w)\frac{1-a_m^2}{1-a_m w}.
$$

Choose $a_m$ to maximize $|P_m|$ on $[0,1/8]$. Ties are harmless.
A finite-difference lower bound for monic polynomials on the interval
gives $|P_m(a_m)|\ge (16e)^{-m}$. This gives distinct nodes and
a limit point inside the disk. Their Cayley images are real and
lie in $[1,2)$. See [MonicDifference](../TensorOS/MonicDifference.lean)
and [GreedyNodes](../TensorOS/GreedyNodes.lean).

Given sample values $f_j$, set $D_0(k)=f_k$ and

$$
 D_{m+1}(k)=\frac{(1-a_m a_k)D_m(k)-(1-a_m^2)D_m(m)}
                  {a_k-a_m},\qquad k>m,\qquad L_m f=D_m(m).
$$

[HardyStencil](../TensorOS/HardyStencil.lean) proves that
$L_m f=\sum_{j\le m}w_{mj}f_j$ with real weights, and that
$\sum_{m\le k}B_m(a_k)L_m f=f_k$. There are two estimates on the
same functional.

* For arbitrary sample values the sum of absolute weights is at most
  $(96e)^m$. The greedy choice bounds each column by twice its diagonal
  product, and triangular inversion costs at most $3^m$ before division
  by that product. See [HardyWeights](../TensorOS/HardyWeights.lean).
* For values of a holomorphic function bounded by $B$ on the disk,
  $|L_m f|\le 2B$ for every $m$. The contour formula for $D_m(k)$
  uses the integrand $f(w)/(P_m(w)(w-a_k))$. On circles tending to
  the boundary, each factor of the finite Blaschke product has
  modulus tending uniformly to one. See
  [HardyCircle](../TensorOS/HardyCircle.lean) and
  [HardyContour](../TensorOS/HardyContour.lean).

On $|w|\le R<1$ the bound $|B_m(w)|\le 2((1+R)/2)^m$ holds.
Subexponential coefficient growth therefore suffices for locally
uniform convergence. Interpolation and the identity theorem identify
the trace first at the nodes and then at all positive real gaps.
[NewtonSeries](../TensorOS/NewtonSeries.lean) and
[NewtonTrace](../TensorOS/NewtonTrace.lean) implement these steps.

## The reflection cut

For a finite word choose some of its gaps as marks. A marked gap carries
one of the coefficient functionals. Cut at a median mark. The functionals
strictly to the left and right give finite linear combinations of
reflection vectors. The reality of the weights accounts for conjugation
on the left. Reflection positivity and polynomial growth in one real
shift give a bounded holomorphic matrix element. The second estimate
above applies at the cut and gives

$$
 |A|^2 \le 4 |A_{\rm left}|\,|A_{\rm right}|.
$$

The two children are reflected doubled words with the new middle gap
unmarked. If the parent has length $n$ and $k$ marks, their lengths
$p,q$ and mark counts $i,j$ satisfy

$$ p+q=2n,\qquad i+j=2k-2,\qquad \max(i,j)\le k. $$

This accounting includes repeated labels and tensor components.
[Blocks](../TensorOS/Blocks.lean), [Separation](../TensorOS/Separation.lean)
and [RealSchedules](../TensorOS/RealSchedules.lean) verify the identities
and all separation and support conditions.

## Two choices of depth

At each cut the average of the charges $2^i,2^j$ is at most
$\tfrac34\,2^k$. [SharpBalance](../TensorOS/SharpBalance.lean) makes
this contraction uniform in the initial number of marks.

For qualitative analyticity, fix a word and $\varepsilon>0$. Choose a
finite depth $d$ with $8\cdot 2^k e^{-d/4}\le\varepsilon$. Real-word
bounds up to arity $2^d n$ now suffice. The first estimate on $L_m$
has logarithm at most $8m$, so the coefficients are bounded by
$C_\varepsilon\exp(\varepsilon M)$, with $M$ the total degree.
One can choose $\varepsilon$ separately on each compact set of the
polydisk. The unrestricted dependence of $C_\varepsilon$ on the depth
does not supply a tempered boundary. See
[FiniteReflection](../TensorOS/FiniteReflection.lean),
[SmallGrowth](../TensorOS/SmallGrowth.lean),
[BoundedWords](../TensorOS/BoundedWords.lean) and
[QualitativeTimes](../TensorOS/QualitativeTimes.lean).

For the quantitative theorem let the depth grow logarithmically in the
degree. A common real bound of order $\exp(n(a+b\log n))$ now gives a
polynomial in the total degree with exponent linear in the arity.
[Arity](Arity.md) details the constants and the boundary estimate.

## Where the real data come from

The smeared version [ProductGrowth](../TensorOS/ProductGrowth.lean)
applies the construction to component labels carrying compact Gevrey
probes. In the pointwise version [PointBlocks](../TensorOS/PointBlocks.lean)
an entry is a component and a spatial position. The time stamp at site
$j$, starting at zero, is $(2j+1)\delta$ plus all active gaps before
that site. Each reflected point state is a limit of compact probes.
[Localization](LocalizationPlan.md) explains the passage to such
states and [TimeBoundary](TimeBoundary.md) gives the spacetime argument.
