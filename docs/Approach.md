# Lorentz covariance and locality

This note gives the finite rotation and spacelike overlap arguments after the [spectral support proof](TimeBoundary.md).

## Euclidean to Poincaré covariance

For a list of species and tensor components $i$ write $p_i$ for the product of the factors $\mathrm i$ contributed by its time indices. For a holomorphic family $F$ the ordered Euclidean trace is
$$ S_i(x)=p_i F_i(Dx),\qquad D=\operatorname{diag}(\mathrm i,1,1,1). $$
Test translation invariance and proper rotation covariance on the Schwartz space with all jets vanishing on each coincidence diagonal. A change of variables with explicit transformed tests gives the transformation law of this trace on any overlap of two time-ordered patches. Compact supports strictly inside the patches suffice. The proof uses the fundamental lemma for smooth compact tests and continuity of the densities.

Every proper orthochronous Lorentz transformation factors as a boost of rapidity $t$ times a spatial rotation $k$. Vary the boost by setting $A(z)=B(zt)k$ and scale only the time component of the translation by $z$. At an imaginary parameter $z=\mathrm i s$ the matrix $D^{-1}A(z)D$ is a real proper rotation, and the conjugated displacement is real. At real $z$ we have ordinary Poincaré motions, preserving the tube of forward imaginary differences. The matrix identity
$$ A(\mathrm i s)D=D R(s) $$
converts each component weight in the analytically transported finite sum, including the full product over mixed species. The imaginary-axis identity holds for all sufficiently small real $s$ at each ordered configuration. The identity theorem along the real parameter line then yields equality at $z=1$. Uniqueness on the Wick slice gives equality throughout the tube. No complex Lorentz group transitivity, decomposition into irreducibles or single-valued extension to an enlarged tube is needed.

The covariance argument requires a holomorphic function representing the Euclidean data inside the ordered chamber. Construction of that function is a separate analytic problem. The distributional version also uses existence of the tempered boundary.

## One time gap

The aim here is an analytic construction using reflection positivity, Euclidean translations and polynomial growth. For a family of positive-time packets write $K_{ab}(s+t)$ for the reflected form on packets shifted by $s,t\ge0$. In the reflection Hilbert space the associated vectors $v_a(t)$ satisfy
$$ \langle v_a(s),v_b(t)\rangle=K_{ab}(s+t). $$
The scalar function $\|v_a(t)\|^2$ is log-convex on arithmetic progressions by Cauchy–Schwarz. Polynomial growth forces it to be non-increasing. Consider the entire functions
$$ P_N(z)=\exp(-Nz)\sum_{k\ge0}\frac{(Nz)^k}{k!}v_a(k/N). $$
For $z$ in the closed right half-plane, combining powers at fixed total degree yields
$$ \|P_N(z)\|^2=\langle v_a(0), P_N(2\operatorname{Re} z)\rangle. $$
The right hand side is bounded by $\|v_a(0)\|^2$. On the positive real axis the Poisson weights have mean $t$ and variance $t/N$ in the variable $k/N$. This gives norm convergence to $v_a(t)$ by continuity. A Vitali argument with scalar projections of differences then supplies a Hilbert-valued holomorphic limit in the open half-plane. This route is designed to avoid a spectral theorem in the construction of this first continuation.

A continuation in one gap between two **smeared** blocks, even with arbitrary arities, is not by itself an unsmeared joint continuation to the full tube. Control of simultaneous complex gaps, the distributional boundary and locality must be tracked separately.

## Locality from permutation symmetry

The proof in `TensorOS.Locality` uses the full tangential
boundary theorem of TensorWightman. For a real proper rotation $U$
consider $A_U=DUD^{-1}$ acting on each complex point. Compare the
analytic function transported by $U$ with the original function in
any permuted ordering on their common domain. The domain is convex.
If the intersection is nonempty it has a Wick point, since in the
decomposition $z=Dx+\mathrm i Dy$ with real $x,y$ the imaginary
time components of $A_U z$ depend only on $x$. They are exactly the
times of $Ux$. The same observation applies to the permuted ordering.
Hence a neighborhood of a real Euclidean configuration is available
for the uniqueness theorem. Distributional E1 and E3 give the
identities on this neighborhood by compact testing.

For equal imaginary parts at a single adjacent pair, assume the
difference of its real parts is spacelike. Give every other gap
strictly positive imaginary time. A sufficiently small rotation in
the time plane of the spatial difference puts this configuration in
one rotated chart. The adjacent gap goes inside the forward cone and
the other gaps stay inside by openness. This chart provides a common
continuous extension at the face for the original and swapped orders.
One can first restore a small strictly positive imaginary gap, then
let it shrink while holding the other heights fixed. On the compact
support of a separated test the two orderings have a difference
tending uniformly to zero. Finally let the other heights go to zero.
The all-directions boundary value controls this iterated approach.
Lean implements the two limits using `Filter.curry`. No quantitative
lower bound on the smallest gap relative to the largest is needed.

## Conditional reduction and its discharge

`TensorOS.Euclidean.reconstruct` and `TensorOS.Euclidean.operators`
combine the preceding arguments with the packet approximation proofs
of positivity and clustering. `Euclidean` includes normalization,
Euclidean invariance with the tensor action, reflection positivity,
bosonic symmetry and spatial clustering. The distribution space encodes
continuity at each arity. A separate hypothesis `Extends` asks for a
holomorphic function for each word with the polynomial estimates of
`AnalyticData.Controlled` and the compact ordered test identity.
All boundary distributions, spectral support, spacelike commutativity,
covariance, positivity and the cluster condition on the Minkowski side
follow. A cyclic operator theory with the generated domain follows
as well. Uniqueness is for a boundary representing the Euclidean
data and for cyclic systems matching these kernels.

`Euclidean.reconstruction_iff` records both directions of this
reduction. In the reverse direction the definition of `Boundary` already
includes a representing holomorphic family. The proof of the remaining implication from the growth hypothesis
is given separately by `OSGrowth.extension`. The proof passes
through [joint time continuation](Newton.md), [localization](LocalizationPlan.md)
and [one-direction boundary calculus](TimeBoundary.md).
`TensorOS.reconstruction` and `TensorOS.operator_reconstruction`
therefore have no extra analytic premise.
