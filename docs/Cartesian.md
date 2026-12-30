# Transporting real rotational multiplets to tensors

The tensor proof works for all ranks. A representation with its own
matrix labels can be included using the following change of fields.
For the proof see Section 14 of [the manuscript](../paper.pdf). For
an application that also matches physical phases see
[the multichannel theorem](../audit/aperanton/Equivalence.md).

## The data

Each multiplet has a finite real basis, a continuous matrix
representation $D$ of $SO(4)$ and a diagonal matrix $H$ of signs.
With $\theta$ the Euclidean time reflection, require

$$ D(\theta R\theta) H=H D(R). $$

This is the [Action](../TensorOS/ParityAction.lean) input. The set of
multiplets can be infinite, with no common dimension bound. A channel
selects a basis vector of one multiplet. Supply complex linear
functionals on joint compact tests off the diagonals for every mixed
word. The [invariance record](../TensorOS/CartesianSymmetry.lean)
includes the unit, translations, permutations and proper rotations
acting on the **columns** of the representation matrices. It does
not require a holomorphic representation of the complex group.

## Why finite sums suffice

Extend the action to $O(4)$ by the rule $\widetilde D(R\theta)=D(R)H$.
For a fixed column $h_j(U)=\widetilde D(U)e_j$, integrate

$$
 v_{j,\beta,\alpha}=\int_{O(4)}
       \left(\prod_\ell U_{\alpha_\ell\beta_\ell}\right)h_j(U)\,dU .
$$

Here $\alpha,\beta$ are strings of any common length, and $dU$ is
Haar probability measure. A functional annihilating these moments
annihilates the whole column. Indeed, coordinate polynomials are
dense in continuous real functions by Stone–Weierstrass. Test against
the scalar column itself and use full support. At the identity
the column equals $e_j$. A subspace of a finite-dimensional real
space is closed, so a **finite** linear combination of the moments
gives $e_j$. See [OrthogonalMoments](../TensorOS/OrthogonalMoments.lean)
and [TensorMoments](../TensorOS/TensorMoments.lean).

Left invariance gives

$$ \widetilde D(R)v_{j,\beta,\alpha}
     =\sum_\gamma \left(\prod_\ell R_{\gamma_\ell\alpha_\ell}\right)
                  v_{j,\beta,\gamma}. $$

The special case $R=\theta$ matches all the time signs. Take the
multiplet, column, degree and $\beta$ as species and $\alpha$ as the
tensor polarization. Products of these moments' coordinates give
the [forward map](../TensorOS/CartesianFamily.lean). Products of
the finite expansions give a [left inverse](../TensorOS/CartesianDecoder.lean).
The expansion need not be unique. The proof gives existence without
an algorithm bounding the largest required rank.

## What is preserved

* The two [algebraic spans](../TensorOS/CartesianSpan.lean) are equal
  at every length. There is exact recovery on all original words.
  Redundant Cartesian descriptions are allowed.
* For any finite alphabet, each change sees only finitely many input
  components. Absolute row sums cost at most an exponential in length.
  Thus the [joint shell bound](Compact.md) is equivalent in the two
  descriptions. The [channel bound](Gaussian.md) is preserved as well.
* The Gram forms and their Hermitian parts are related by congruence.
  [CartesianPairing](../TensorOS/CartesianPairing.lean) proves
  positivity in both directions by recovering the chain vectors.
  The adjoint projection commutes with lifting.
* [CartesianReconstruction](../TensorOS/CartesianReconstruction.lean)
  reconstructs a unique flat extension and physical partner of the
  lifted array under the shell bound and full positivity. Its
  conclusion includes kinematics, the output growth estimate and
  equivalence of clustering. Under only real-part positivity the
  projected data satisfy the full hypotheses.

The [representation-theoretic precedent](../audit/PriorArt.md#reflection-and-representations)
is classical. The formal conclusion concerns the whole system of
functionals, inequalities and reflected vectors. A spinor representation
of a covering group is outside these assumptions.
