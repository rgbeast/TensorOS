# From time sections to the spacetime tube

This argument proves `OSGrowth.extension`. It begins with the joint time continuation in [LocalizationPlan.md](LocalizationPlan.md). At this stage only the time variables are complex. The input consists of normalization, E1, E2, temperedness on the flat test subspace and the arity-linear bound. E3 and E4 enter later in the reconstruction.

## A single tempered boundary

Let $G_i(x,\tau)$ be the continuation, with $\operatorname{Re}\tau$ strictly increasing. The variable $x$ is an event tuple, and the value is independent of its time entries. Define

$$
W_i(z)=G_i(\operatorname{Re} z,-\mathrm i z^0).
$$

The imaginary spatial coordinates are discarded. On the difference tube this auxiliary function is continuous, with the polynomial bound inherited from $G_i$. For $u$ strictly increasing let $Y(u)_k=(u_k,0,0,0)$. Along $z=x+\zeta Y(u)$ the wave is holomorphic for $\operatorname{Im}\zeta>0$. This also works above any fixed weakly admissible base height.

[RayCalculus](../TensorOS/RayCalculus.lean), [RayLimits](../TensorOS/RayLimits.lean) and [RayCarrier](../TensorOS/RayCarrier.lean) adapt arguments from TensorWightman to this one-direction setting. Smearing against a Schwartz test gives a holomorphic function of $\zeta$. Real translation differentiates the test. The Cauchy–Riemann equation and the polynomial estimate then give uniform linear errors for weak boundary convergence on parallel rays, using the boundary power estimates in TensorWightman. The limiting functional is tempered. To compare two strict directions $Y(u),Y(v)$, approach the boundary along their sum. The uniform estimate obtained by moving in direction $Y(u)$ from the base height $sY(v)$ gives the limit on $Y(v)$, and interchanging $u,v$ gives the limit on $Y(u)$. This proves [TimeBoundary](../TensorOS/TimeBoundary.lean). For a fixed direction the large-height bound and the Fourier tilt in a strip give spectral support on its closed dual half-space.

## Rotating the scale

Fix a spatial unit vector $d$. Write $Vx=(d\cdot\mathbf x,0)$ and $Hx=(0,x^0 d)$ at each event. Thus the Euclidean rotation generator is $V-H$ and the boost generator is $V+H$. Use $L_D f(x)=df_x(Dx)$. Let $c_{ij}$ be the derivative at zero angle of the Euclidean tensor action, evaluated with the orientation of [RotationFlow](../TensorOS/RotationFlow.lean). Distributional E1, differentiated on the orbit of a compact test supported off the diagonals, gives

$$
S_i(L_{V-H} f) = \sum_j c_{ij} S_j(f).
$$

The derivative on Schwartz tests is proved by the scalar fundamental theorem of calculus and the Schwartz integral, extending the translation proof in TensorWightman. A Hahn–Banach extension permits applying this argument to $S_i$. The entire rotation orbit of the test and the derivative at zero belong to the flat subspace. Thus the choice of extension drops out.

Fix strictly increasing heights $u$. For a compact test $f$, put

$$
P_i(z,f)=\int G_i(x,u-\mathrm i z x^0)f(x)\,dx .
$$

The open set of $z$ for which the real times remain strictly ordered on the test support contains the whole real axis. It can depend on $u$ and on the test. At $z=\mathrm i q$ with real $q\ne 0$ close to zero, set $y^0=u+qx^0$, $\mathbf y=\mathbf x$. Transport the rotation equation by this affine map. The same real Haar factor occurs on each term. With $D_{u,d}f(x)=df_x((0,u_kd)_k)$ the resulting identity is

$$
P_i(z,L_V f)-q^2P_i(z,L_H f)-q P_i(z,D_{u,d}f)
=q\sum_j c_{ij}P_j(z,f).
$$

After using $q=-\mathrm i z$ every term is holomorphic on the given open set. The identity theorem along the real axis takes the equality to $z=1$. The sign of $q^2$ changes the difference of generators into their sum. Replace $u$ by $su$ and let $s\downarrow 0$. The affine derivative is proportional to $s$ and is applied to a fixed Schwartz test with a finite weak limit. For the temporal boundary $T$, still in Euclidean component normalization, this proves

$$
T_i(L_{V+H}f)=-\mathrm i\sum_j c_{ij} T_j(f).
$$

See [ScaleEquation](../TensorOS/ScaleEquation.lean), [ScaleContinuation](../TensorOS/ScaleContinuation.lean) and [BoundaryWard](../TensorOS/BoundaryWard.lean). No spatial derivative of the continued point function is taken.

## Spectral support and the canonical extension

Cutoff approximation extends the weak equation to all Schwartz tests. At any fixed list of species there are finitely many components. On a boost orbit of a test their evaluations solve a constant-coefficient linear ODE. Uniqueness propagates simultaneous vanishing. This weaker consequence of covariance already suffices for support.

Apply the half-space argument to the auxiliary wave in real linearly changed coordinates. The trace is the original trace with the test pulled back by the boost. Simultaneous vanishing implies that the original boundary obeys each of these boosted half-space restrictions. Weakly increasing heights follow by closure. A step in just one gap reads off the corresponding suffix energy in the chosen frame. All boosted energies are nonnegative, forcing a future causal suffix momentum. The initial step can have either sign, so total momentum vanishes. A finite subcover of each compact Fourier test support implements the intersection argument. See [BoostCone](../TensorOS/BoostCone.lean) and [Ward](../TensorOS/Ward.lean).

Finally remove the scalar factor $p_i$ from $T_i$. TensorWightman supplies the canonical holomorphic Fourier–Laplace kernel for the resulting supported distribution. Its values agree with $p_i^{-1} W_i$ on each pure time slice by the one-variable boundary uniqueness theorem `TimeSections.slice`. This recovers every ordered Wick pairing. The full tensor transformation law now follows by the independent orbit argument in [Approach.md](Approach.md).
