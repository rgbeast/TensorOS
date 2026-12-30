# Reading the assumptions from the Lean definitions

We derived the conventions below from the Lean definitions and
compared them with the [mathematical statement](../docs/Statement.md).
This second derivation is part of the internal review.
[Conventions.lean](Conventions.lean) imports the public root and tests the
numerical and algebraic conventions without using an example as a premise
of reconstruction.

## Objects and tests

* One species carries every ordered string of $r$ indices in
  $\{0,1,2,3\}$. A word may mix species and ranks. The action is the
  tensor power of the defining representation on the **test
  polarizations**. No quotient by a symmetry, trace, divergence or gauge
  ideal is built in. Rank zero and an empty family are allowed.
  Arbitrarily many species can be used, with no common bound on their
  ranks. Statements about a countable list of readings apply per word
  unless the total label set is countable.
* [E0](../TensorOS/EuclideanTests.lean) gives an actual continuous
  complex-linear map on a subspace of the joint Schwartz space, in its
  subspace topology. The exceptional set is the **union** of pair
  diagonals. All real Fréchet jets, including the value, vanish there.
  At order three, a test near $x_1=x_2\ne x_3$ already has this
  restriction. Multiplication by $|x_1-x_2|^2$ alone does not enforce
  it. A distributional derivative of a delta function on such a diagonal
  is invisible. Uniqueness of a full Schwartz extension of the
  *Euclidean* distribution would be false. At orders zero and one
  the condition is void. Normalization fixes the value at order zero
  on the one-point configuration space.
* The [coordinate growth condition](../TensorOS/OriginalGrowth.lean)
  takes a finite set of species **before** the order, component word
  and test. The constants may depend on this set. There is one
  common weight for derivatives of all orders up to $ns$. The square
  family of Schwartz seminorms uses orders $a,b\le ns$ independently,
  not their sum. Changing families incurs factors depending on $n$
  that have to be paid for. The estimate starts at $n=1$.

## Two sign checks

Write $A_i$ for an ordered density. The rotation clause of
[E1](../TensorOS/WeakCovariance.lean) reads
$S_i(f\circ U)=\sum_b U_{bi} S_b(f)$, with a product of entries over
all slots. Replace $Ux$ by $y$ in the integral. On the common ordered
patch this gives $A_i(x)=\sum_b U_{bi} A_b(Ux)$. If $U$ sends
$(t,x)$ to $(x,-t)$, the input time label of a scalar-vector pair
picks the **negative** first spatial component on the rotated side.
Using rows here would reverse this answer. For $D=\mathrm{diag}(i,1,1,1)$
both off-diagonal entries of the same $2\times2$ block of $DUD^{-1}$
are $i$. This checks both the matrix convention and the Wick multiplier.
The transport of the physical event $(x,y,z,t)$ starts with $t$ and
continues with $x,y,z$. Position and tensor labels have different
index conventions in the time-last library.

Let $N_0(a)$ count all time indices, $p_a=i^{N_0(a)}$ and
$\epsilon_a=(-1)^{N_0(a)}$. The [reflected form](../TensorOS/Packets.lean)
reverses the entire first list of *sites*, conjugates the joint test
and changes the signs of the times. The tensor slots within a site
remain in order. For lengths two and one the times become
$(-t_2,-t_1,u)$ and the labels $(a_2,a_1,b)$. For a vector with
a time index $(\epsilon,p)=(-1,i)$, for $T_{00}$ it is $(1,-1)$.
For a scalar followed by a time vector against one spatial vector,
$\epsilon_a p_{a^\mathrm{rev} b}=-i$. In general this is
$\bar p_a p_b$. Omitting the sign on the left would give a negative
squared norm in a time component with nonzero norm.

The matrix requirement ranges over **all** finite lists, including the
vacuum, mixed lengths and complex coefficients. A packet has joint
closed support inside $0<t_1<\cdots<t_n$. It need not factor over sites.
Nonnegativity means that the entire quadratic expression is a nonnegative
real. A real-part inequality alone would miss the anti-Hermitian part.
[Reality](../TensorOS/Reality.lean) records the extra identity needed
for the real-part version. [E3](../TensorOS/Permutations.lean) moves
labels and arguments together with inverse reindexing of the test.
No fermionic sign is present.

## Clustering and spectral output

The quantifiers of [E4](../TensorOS/Cluster.lean) only constrain
translations admitting the stated flat translated product. A pair of
nonvanishing one-site Gaussians does not supply such a product, even
far out in space. Two compactly supported tests do supply it for all
sufficiently large spatial displacements, since cross coincidences
then avoid their combined support. The proof needs this latter
nonvacuous case. It obtains the Wightman cluster assertion for arbitrary
Schwartz blocks along each fixed spacelike direction. The reverse
argument must also handle noncompact tests whenever the product is
admissible. Replacing E4 by a claim about all translated Gaussian
products would change the problem.

The target [Wightman record](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/WightmanAxioms.lean)
uses full joint tempered distributions, all component words, positivity,
normalization, proper orthochronous covariance, spectral support, adjacent
locality on compact tests with spacelike support and clustering. The
adjacent locality clause is a distributional vanishing statement on an
open region. It does not prescribe point values on its boundary.
The operator reconstruction is an additional theorem.

For the difference variables $\Delta x_1=x_1$ and
$\Delta x_j=x_j-x_{j-1}$ the first dual variable vanishes, while
the others are future causal suffix momenta. Test the second slot with
energy $E$, spatial covector $P$ and separation $(t,x,0,0)$.
The exponent is $-Et+iPx$. The spatial variable here is **lowered**
relative to the physical Fourier momentum. Thus the ordinary inverse
phase $i(E t-\mathbf p\cdot\mathbf x)$ has the expected damping at
positive imaginary time. A condition on the first absolute imaginary
time would be spurious. At order one there is only total momentum zero.
At order two there is precisely one constrained suffix.

## Check against a nonzero tensor example

In the [free client](../applications/PC141OS.lean),
`tensorEquiv.symm_apply_apply` returns exactly the kernels of the
massive free field with its stress tensor. In the pinned application
[the stress label](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/free/PC141FreeStress.lean)
maps to $T_{ij}$ without a scaling factor. The local charge uses
$T_{00}$ with a compact time smearing of integral one and a spatial
plateau. The application imports the proof of this local law. The two
Wick factors and the even reflection sign of $T_{00}$ above give the
same physical component after inversion. No Euclidean charge equation
has been assumed.

[The spectral input](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/free/PC141Free.lean)
has energy bounds $(-\infty,m]$ and probe mass set $[2m,\infty)$.
The packet ratio uses a shift $s$ in a matrix element, or $s/2$ on
both sides of a norm. Its supremum is $e^{-sm}$, not $e^{-2sm}$.
The symbol `Gap M (2*m)` consequently yields the physical bound $m$.
This exercise checks normalization and transfer from the pinned result.
It neither constructs an interacting model nor proves the factorial
input estimate for this particular free hierarchy.
