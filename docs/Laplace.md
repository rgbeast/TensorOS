# The range of the Euclidean restriction

The quantitative hypothesis of [OS II, §IV](https://doi.org/10.1007/BF01608978)
is a sufficient condition. There is also an exact criterion on the
Euclidean distributions. The formulation here uses compact ordered tests,
relative momenta and continuous seminorms on an ambient Schwartz space.
It serves the role of the transform condition in OS II, §III. We have
not identified every locally convex topology in that paper with a Lean
definition.

## A restriction estimate

Let $f$ be a compactly supported flat test in the strictly time-ordered
chamber $O_n$. Use $\Delta x_1=x_1$ and $\Delta x_j=x_j-x_{j-1}$ for
$j>1$. Write $p_j=(E_j,\mathbf p_j)$. On the closed cone $K_n$ given
by $p_1=0$ and $E_j\ge |\mathbf p_j|$ for $j>1$, form

$$
 Lf(p)=\int f(x)\exp\!\left(\sum_j
    -E_j\Delta t_j+\mathrm i\,\mathbf p_j\cdot\Delta\mathbf x_j
 \right)\,dx.
$$

The conventions are [`Laplace.transform`](../TensorOS/LaplaceCriterion.lean)
and [`Cone.exponent`](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/Tubes.lean). A representative $g$
is any Schwartz function of the $n$ four-momenta with $g|_{K_n}=Lf$.
The definition makes sense at order zero as well. The estimate
`LaplaceBound S` asks that for every word $i$ there be a continuous
Schwartz seminorm $P_i$ with

$$ |S_i(f)|\le P_i(g) $$

for **every** such pair. In particular, demanding the estimate for one
preferred representative would change the hypothesis.

[Actual representatives](../TensorOS/LaplaceTest.lean) exist. Use the
smooth Schwartz packet of the damped exponential for each ordered point
and integrate these packets against $f$. Their seminorms are integrable
on the test support, so continuous linear functionals can be taken
through the integral.

## Sufficiency and necessity

[Hahn–Banach](../TensorOS/LaplaceExtension.lean) extends the functional
$(f,g)\mapsto S_i(f)$ on the graph of this relation with the same
dominating seminorm $P_i(g)$. It vanishes on the entire first axis.
Thus there is a continuous functional $W_i$ with $W_i(g)=S_i(f)$.
Taking $f=0$ forces it to vanish on every representative vanishing on
the cone. Removing $p_i=\mathrm i^{N_0(i)}$ from the Wick convention
and returning to position variables gives a distribution with the
required spectral support. The averaged representative proves the
ordered identity for its canonical kernel. This proves
[`LaplaceBound.extension`](../TensorOS/LaplaceSufficiency.lean).

Conversely, suppose the ordered boundary is $B$ and E1 holds.
The relative momentum distribution of $B_i$ annihilates every Schwartz
function vanishing **pointwise** on $K_n$. This step needs care.
Distributional support in a closed subset alone would allow transverse
derivatives. Translation invariance pins the first momentum to zero by
evaluation, and the remaining closed product of causal cones has dense
interior. Vanishing on it forces all jets to vanish there. The
[necessity proof](../TensorOS/LaplaceNecessity.lean) obtains

$$ S_i(f)=p_i\operatorname{relative}(B_i)(g) $$

on every pair, so one can use the absolute value of this continuous
functional as the seminorm. The [two-sided result](../TensorOS/LaplaceEquivalence.lean)
follows by combining this equivalence with the general reconstruction
and the [reverse theorem](Reverse.md).

## Locality of the estimate

Under normalization, E1 and E2, the ordered density is real analytic
even without a growth hypothesis. [`local_laplace_iff`](../TensorOS/LocalLaplace.lean)
allows the extra estimate to be checked in a single nonempty open
subset of $O_n$ per word. This subset may be small in all $4n$ coordinates.
The Hahn–Banach construction still supplies spectral support by taking
$f=0$. The two candidate densities agree on the subset by compact
testing. Real analytic uniqueness on the convex chamber gives equality
throughout it. [PositiveDetermination](../TensorOS/PositiveDetermination.lean)
handles another useful comparison with **all** positive ordered compact
tests, using translations to remove the first-time restriction.

## A common sequence of measurements

[`Laplace.Determining`](../TensorOS/LocalWindow.lean) only asks that a
test subspace distinguish real analytic functions on the chamber.
The full space, a window and the span of the [shrinking probes](Germs.md)
are examples. In each case the set of all momentum representatives of
these ordered tests is dense in the entire relative Schwartz space.
Indeed a continuous annihilator vanishes on the kernel of restriction
to the cone. It gives a spectrally supported distribution whose Wick
kernel vanishes on the chosen probes. Real analytic determination and
Wick uniqueness imply that this distribution is zero.
[Density](../TensorOS/LaplaceDensity.lean) follows by duality.

Choose a sequence $(f_j,g_j)$ dense in the graph. Its momentum projection
is dense too. By continuity the estimate on the graph is equivalent to

$$
 \exists C\in\mathbb N,\ \exists J\subset\mathbb N^2\text{ finite},\
 \forall j,\quad |S_i(f_j)|\le C\max_{(a,b)\in J}P_{a,b}(g_j),
$$

where $P_{a,b}$ are the standard Schwartz seminorms and the empty
maximum is zero. This is [`checked_correspondence`](../TensorOS/CountableLaplace.lean).
The discrete choices can vary with $i$. The sequence is fixed by the test
system and the arity. No data from a particular field theory enter it.

For a Minkowski test $F$, select indices $j(k)$ with
$g_{j(k)}\to\operatorname{toRelative}(F)$. The inverse is the explicit
limit

$$ B_i(F)=\lim_k p_i^{-1}S_i(f_{j(k)}). $$

[`Boundary.inversion_on`](../TensorOS/InversionSequence.lean) proves
this for any determining system. [EuclideanInversion](../TensorOS/EuclideanInversion.lean)
goes in the other direction by integrating a moderate density on finite
meshes. The selection of probes and subsequences uses classical choice.
There is no rate of convergence or condition-number estimate here.
