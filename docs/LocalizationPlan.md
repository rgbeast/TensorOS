# Localization in the real ordered chamber

The proof first derives an ordered density from the one-gap estimate, then applies joint time continuation at point insertions. The only uniformity needed for localization at order $n$ is over finitely many species through order $2n$. The seminorm bounds on this finite family follow from continuity in E0, as proved in [FiniteOrders](../TensorOS/FiniteOrders.lean).

## Localization by a frequency estimate

Work near a real ordered configuration with all gaps at least $\delta>0$ and all positions bounded by $R$. Take a compact product cutoff $\chi$ centered there, of width much smaller than $\delta$, with value one at the center. An explicit one-site cutoff can be obtained from products of the flat exponential glue in the positive and negative coordinate directions. Bound its derivatives by $C(C(N+1)^3)^j$ for $j\le N$, with the expected rescaling by the inverse width.

Test the distribution against $\chi e^{i\xi x}$ to obtain an integrable bound uniform in the center. For each real covector choose a cut and a small proper Euclidean rotation so that translation of the suffix in the new time direction has frequency $\lambda$ of order at least $|\xi|$ divided by a polynomial in $n,R,\delta^{-1}$. The directions span the real configuration space. The first, whole-list translation is admissible by itself. All real points in the cutoff support must stay ordered after the rotation, with enough room at the selected seam. E1 replaces the rotated components by a finite sum. On a fixed finite set of species the tensor weights cost at most a constant to the power $n$.

For high frequency take $h=\pi/|\lambda|$ so that translation flips the phase. In the right packet replace its real cutoff $\psi$ by $(T_h-1)^j\psi$ before modulation, where $T_h f(x)=f(x-hv)$ and $v$ is the common future time translation. This operation may entangle the sites of the right packet. One-gap continuation accepts arbitrary joint test functions on that block. With the left packet fixed let $F_j(z)$ be the resulting one-gap branches. Real linearity and the sign flip imply
$$
 F_{j+1}(z)=-F_j(z+h)-F_j(z)
$$
first for real $z>0$, then on the entire right half-plane by uniqueness. Equivalently
$$
 2 F_j(z)=-F_{j+1}(z)-(F_j(z+h)-F_j(z)).
$$
The finite-order and support estimates on the two reflected norms give $|F_j|\le B(hD)^j$ for $j\le M$, with $D$ polynomial in $n,R,\delta^{-1}$ and $B$ of order $\exp(n(a+b\log n))$ times a polynomial in $|\xi|$ of degree at most $cn$. This uses the mean-value bound for finite differences of $\psi$ and its derivatives and a separate derivative estimate for the modulation. No differentiability of a distribution-valued curve is needed.

Apply Cauchy's derivative estimate on successively smaller half-planes, each step using a margin comparable to the chosen seam gap divided by $M$. This gains a factor of $h(D+C M/\delta)$ per iteration. Take $M$ linear in $n$ sufficiently large to absorb the polynomial dependence on $|\xi|$ and the real dimension $4n$. For low frequencies use the original distribution estimate directly. Fourier inversion now gives a continuous local density for the real ordered distributions with a bound $\exp(n(a'+b'\log n))$ at controlled real positions and gaps. The constants in this last step matter. The balanced cutting argument needs the exponent linear in the reflected word length.

## Verified frequency estimate

Theorem [`WindowGrowth.wave_decay`](../TensorOS/WaveDecay.lean) takes a word of length $n>0$ in species of rank at most $p$, the normalization, E1, E2 and a finite-window bound through order $2n$ on these species. The centers have norm at most $R\ge 1$ and pairwise ordered time separations at least $16w$ for $0<w\le 1$. Use the product $\chi$ of the basic cube probes of width $w$. For every real-linear purely imaginary exponent $\xi$,
$$
  |S_i(e^{\xi(\cdot)}\chi)|(1+\|\xi\|)^{8n}\le A(n,R,w)^n.
$$
The expression for $A$ is `Local.coefficient`. Its dependence on $n,R,w^{-1}$ is polynomial for fixed OS II parameters and tensor rank. The norm on the event space is the coordinate supremum norm. Changing the Euclidean frame costs at most $(4^p)^n$. Time itself and three rotated time directions with sine $q=w/(2R)$ suffice. The selected suffix translates at a frequency at least $q\|\xi\|/(16n)$. The orientation of the reflection cut, conjugation of the left packet and the phase of the additional time shift are accounted for in `Shape.pairing_norm`. The choice $M=(2s+8)n$ pays for the reflected derivative orders $2sn$ and leaves $8n$ inverse powers. The estimate is proved before any pointwise Schwinger functions are introduced.

## Verified removal of the smearing

For the real Fourier pairing in the flattened Hilbert space, each coordinate of frequency $v$ is bounded by the operator norm of $\xi_v=2\pi\mathrm i\langle v,\cdot\rangle$. A dominating integrable product is $\prod_j(1+v_j^2)^{-1}$. Its integral is exactly $\pi^{4n}$. The proof uses Lebesgue measure on the time-first event coordinates. The map to Euclidean space preserves this measure.

Extend a zero-diagonal functional continuously to the Schwartz space by Hahn–Banach. Every test sent to the extension in the local inverse Fourier identity is multiplied by a cutoff supported inside the ordered chamber. The identity uses the modulation and Schwartz integral results of TensorWightman. A Fourier integral then gives a continuous density $D_\chi$ for $\chi S$. For two cutoffs $\chi,\psi$, compact testing gives $D_\chi\psi=D_\psi\chi$ throughout the chamber. Nonnegative cutoffs can be added, so a compact subset admits a single cutoff positive everywhere on it. Dividing compact test functions by this cutoff on their supports recovers the original pairing. The function $A=D_\chi/\chi$ is continuous, and the usual uniqueness by compact testing makes it independent of the chosen functional extension.

[`E2.ordered`](../TensorOS/OrderedRecovery.lean) produces the ordered density from normalization, E1 and E2, including arity zero. `WindowGrowth.point_bound` gives
$$
 |A_i(x)|\le (\pi^4\,\mathrm{coefficient}(\alpha,\beta,\gamma,w,R,s,p,n))^n.
$$
Localization uses neither clustering nor exchange symmetry. At fixed $n$ the constants and orders can depend on $n$. The quantitative argument reuses a common set of constants across all arities on each finite group of species. [Full pairing](FullPairing.md) explains how E3 extends the density to all distinct configurations.

## Unsmoothed joint continuation

The real point kernel inherits positivity from the Hilbert space of packets. Approximating an ordered point configuration on both sides of a seam in the one-gap estimate gives a bound by the diagonal value at time zero. This proves the Hankel estimate for point insertions, independently of the arity estimate.

For a base spacing $\delta\in(0,1]$, take $w=\delta/8$. A real scheduled word of length $n$ used by the reflection recursion fits in a ball of radius $R+4n$, with $R$ the bound on the spatial data. `Sites.bound` checks a common estimate
$$ (C (n (1+R+\delta^{-1}))^b)^n. $$
The constants $C,b$ are independent of the arity, spatial data and spacing. Apply the balanced reflection recursion with point insertions as letters. This is the second application of the abstract joint-time theorem. The first was to the smeared products. The two applications are independent.

For the arity-uniform version, `OSGrowth.joint_times` gives the joint extension of any set of scheduled gaps. The multivariable Vitali theorem with the Newton grid as determining set gives continuity in the real spatial parameters, jointly with complex time. Changing $\delta$ gives compatible charts by translation invariance and the same uniqueness set. For each word `OSGrowth.temporal` gives a function holomorphic in all complex times $z$ such that $\operatorname{Re} z_i$ are strictly increasing. It has the recovered Euclidean trace. For each $0<\sigma\le1$ below the successive real time gaps, it satisfies a bound
$$ C' (1+\|x\|+\|z\|+\sigma^{-1})^N $$
with constants independent of $x,z,\sigma$. `Chronos.Continues.unique` proves uniqueness on this domain. The spatial variables are still real here. [TimeBoundary](TimeBoundary.md) continues to spacetime. Under normalization, E1 and E2 alone, [`E2.temporal`](../TensorOS/TemporalTrace.lean) already gives the holomorphic trace and joint continuity by the finite-depth argument in [Newton](Newton.md). The polynomial bound is additional information.
