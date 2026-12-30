# Quantitative control of the Newton series

This note gives the uniform bounds behind [UniformTemporal](../TensorOS/UniformTemporal.lean). We work with arbitrary words over a fixed finite set of species. The real seed estimate from [SiteGrowth](../TensorOS/SiteGrowth.lean) has a common constant $C>0$ and a natural exponent $b$,

$$
 |S_i(x)|\le (C(nL)^b)^n,\qquad L=1+R+\delta^{-1},
$$

at every scheduled real sample used in the recursion. The radius $R$ bounds the spatial sites and the base half-gap is $\delta\in(0,1]$. Both parameters are unchanged when the two sides of an ordered word are doubled.

## Degree in all variables together

In the notation of [Newton.md](Newton.md), let $k$ be the number of active gaps and $M$ the **sum** of the multidegree entries. Each index of every reflected word is at most $M$, even if its sum increases. Set $T=(M+5)^2$. The initial estimate on the logarithm of a divided difference is

$$ n(A+b\log n)+kT,\qquad A=\log(CL^b). $$

All inequalities are applied to absolute values via exponentials, including when a coefficient vanishes. A median cut gives children of arities $p,q$ and mark counts $i,j$ with
$$ p+q=2n,\qquad i+j=2k-2,\qquad i,j\le k . $$

The key observation is that at least one child loses a mark. Thus
$$ \frac{2^i+2^j}{2}\le\frac34\,2^k\le e^{-1/4}2^k , $$
with a uniform factor independent of $k$. The charge for depth $m$ can be taken as

$$ n\big(A+b(\log n+m)\big)+k+2^k e^{-m/4}T . $$

At the root $k\le n-1$. Taking $m=\lceil4(k+2\log(M+5))\rceil$ gives the coefficient estimate

$$
 |c_{\mathbf j}| \le
 \exp\!\big(n(A+b(\log n+4k+1))+k+1\big)
 (M+5)^{8bn}.
$$

[SharpBalance](../TensorOS/SharpBalance.lean) proves the recursive inequality. [LinearDegree](../TensorOS/LinearDegree.lean) passes to the total-degree bound. This refinement keeps the arithmetic cost of doubling acceptable even on the most unbalanced paths in arity.

## Summability without multiplying the degree by the dimension

Write $d=8bn$. A common Cayley bound $H\ge 2$ with
$$ 2+(1+|z_i|)^2/\operatorname{Re}z_i \le H $$
allows the common radius $u=1-1/(2H)$. Each Newton basis factor has modulus at most $2u^{2j_i}$. Split the geometric decay $u^{2M}$ into equal parts. The first part pays for the polynomial,

$$ (M+5)^d u^M\le 5^d 2d! (1-u)^{-(d+1)}.$$

The remaining multi-index series is a product of geometric sums, contributing $(2/(1-u))^k$. Only one factorial $d!$ is needed. The proofs are in [TotalMajorant](../TensorOS/TotalMajorant.lean) and [CommonRadius](../TensorOS/CommonRadius.lean).

## Temporal estimate

Let $\sigma\le 1$ be a positive lower bound for the successive real gaps of the complex times $z$. Use the chart with $\delta=\sigma/4$. For $W=1+\|x\|+\|z\|+\sigma^{-1}$, we have $L\le4W$ and can take $H=10W^3$ for its extra gaps. [NewtonExpense](../TensorOS/NewtonExpense.lean) collects all factors. With $q=64b+16$ and $D=(40+C+8b+\exp(1))^q$ the result is

$$ |G_i(x,z)|\le D^{n^2} W^{qn},\qquad n>0. $$

This is a uniform estimate for the original tensor components, before taking the Minkowski boundary. The constants are deliberately coarse.

## A common boundary order

The [equally spaced ray](../TensorOS/StandardRay.lean) has imaginary
times $0,t,\ldots,(n-1)t$. Its direction has norm at most $n$ in the
event sup norm. For $0<t\le1$ the estimate above becomes
$$
 |G|\le (D\,12^q)^{n^2}(1+\|x\|)^{qn}t^{-qn}.
$$
Here the real time variables in $x$ are the Minkowski coordinates.
Set $N=qn$ and $w=q+8$. To integrate against a test we use the product
of $(1+x_j^2)^{-1}$ over the $4n$ real coordinates, with integral
$\pi^{4n}$. This costs at most $8n$ additional powers of $1+\|x\|$.
In [RayTests](../TensorOS/RayTests.lean) the derivative of the test in
the ray direction through order $N+1$ costs at most $(2^n)^{nw}$ times
the corresponding operator norm. Both weight and derivative orders fit
into the **same** square of seminorms
$$
 P_{nw}(f)=\max_{a,b\le nw}\sup_x \|x\|^a\|D^b f(x)\|.
$$
The bound on each smeared ray and its first $N+1$ derivatives has the
form $C_f t^{-N}$. The quantitative version of the ray argument
[BoundaryRate](../TensorOS/BoundaryRate.lean) uses $t=u^2$ and replaces
a bound of odd order $2j+3$ in $u$ by one of order $2j+1$, increasing
the constant by at most three and using one more derivative. The last
step removes $u^{-1}$. Thus the boundary is bounded by $3^{N+1}C_f$.
[SchwartzGrowth](../TensorOS/SchwartzGrowth.lean) collects the constants
into $B^{n^2}P_{nw}(f)$ with $B=3^w D\,12^q4^w\pi^4$. The phase on
each tensor component has modulus one. Uniqueness gives this bound
for every represented boundary of the input under normalization, E1,
E2 and the arity-linear estimate alone.

## The original OS II coordinate convention

Let $Q_r$ denote the supremum of the coordinate derivatives of orders
up to $r$ with the common weight $(1+\sum x_j^2)^{r/2}$. The ordering
of the $4n$ coordinates is exactly that of the scalar comparator.
[Coordinates](../TensorOS/Coordinates.lean) proves
$$
 Q_{ns}(f)\le L P_{ns}(f),\qquad P_{ns}(f)\le L Q_{ns}(f),
 \qquad L=(4n+1)^{ns}.
$$
For the first inequality all coordinate vectors have norm one.
For the second we expand a multilinear form of order $b$ into
$(4n)^b$ evaluations on coordinate axes. For positive $n$,
$$
 L\le ((5e)^s)^n(n!)^s,\qquad L\le(10^s)^{n^2}.
$$
The first follows from $n^n/n!\le e^n$. An arbitrary geometric
prefactor can in turn be absorbed into a constant times a fixed power
of the factorial since $2^n\le2n!$. These estimates prove equivalence
of both input conventions, with normalization separate, and both
output conventions. See [OriginalGrowth](../TensorOS/OriginalGrowth.lean)
for the result in the coordinate convention and
[ScalarQuantitative](../comparison/ScalarQuantitative.lean) for the
literal scalar specialization. The constants may vary with the
finite set of species, uniformly in all words and component indices
over that set.
