# Literature and priority review

**Search conducted 29–30 December 2026.** The objective was to
find the nearest statements and proof mechanisms, including work
that could defeat a claim of priority. This is a source comparison
within the project. It is not a referee report or a certificate of
priority. The technical checks are in [Arguments](Arguments.md).
The [search log](queries.tsv) and [pinned comparison files](sources.tsv)
support the software part of the review. See also the [additional
literature review](PriorArt.md) for the extension from compact tests,
positivity, Gaussian examples, representation theory and spectral tests.

## Scope of the comparison

| Question | Finding |
|---|---|
| Do the classical OS theorems address fields with spin? | Yes. The 1973 and 1975 papers treat nonzero spin. The representation, mixed words, test space and growth assumptions specify the result here. |
| Does positivity alone give a tempered Wightman boundary? | The proof distinguishes the ordered density and complex-time continuation from the quantitative boundary argument. The exact range has a separate test. |
| Were diagonal kernels or even orders used before? | Glaser extended positive kernels from the diagonal. Zinoviev used an even-order hypothesis in an equivalence theorem. Their observations and quantifiers differ from the packet test here. |
| What is specific to the analytic proof? | The proof combines localized modulations, rational interpolation and median cuts to control differential order. Reflection, doubling, semigroup methods and the estimates of OS II have direct precedents. |
| How close are the other Lean projects? | Aperanton constructs a multichannel boundary. There are also mixed-spinor continuation results. The detailed comparison below identifies the scope of each argument. |
| What does the tensor correspondence include? | The test-level equivalence, the pairing on the entire flat test space, the comparison of cyclic representations and a check against the scalar statement types. |
| What does the integer criterion decide? | A uniform bound over arbitrarily high resolutions characterizes OS II growth under the basic axioms. No one finite table decides the condition. |
| Does the application establish the Yang–Mills mass gap? | The charge law, stress tensor, threshold and a hierarchy satisfying the reconstruction assumptions remain physical inputs. |

## Classical reconstruction

1. K. Osterwalder and R. Schrader, [Axioms for Euclidean Green's
   functions](https://doi.org/10.1007/BF01645738), *Commun. Math.
   Phys.* **31** (1973), 83–112. Section 5 contains the converse
   direction. Lemma 5.2 obtains separating directions and a constant
   depending on the order by a finite family and compactness.
   Section 6 treats arbitrary spinor fields. The article cannot be
   used as a complete proof of the unqualified forward implication.
2. V. Glaser, [On the equivalence of the Euclidean and Wightman
   formulation of field theory](https://doi.org/10.1007/BF01645941),
   *Commun. Math. Phys.* **37** (1974), 257–272.
   [CERN TH.1706](https://inspirehep.net/files/a675432f6ed086daa62a94292c449b3a),
   §§1–3 and Theorems A and B, explains the failure of Lemma 8.8
   of OS I. In Theorem B real analytic continuation of the diagonal
   of a positive analytic kernel propagates to the mixed entries.
   This is much closer to the Hilbert-valued part of the present
   construction than an appeal to ordinary uniqueness. That result
   concerns continuation. The arity cost of recovering an estimate
   on every flat Schwartz test from localized readings is a separate
   question.
3. K. Osterwalder and R. Schrader, [Axioms for Euclidean Green's
   functions II](https://doi.org/10.1007/BF01608978), *Commun. Math.
   Phys.* **42** (1975), 281–305, with appendix by S. Summers.
   Page 283, remark 5, expressly anticipates the extension to a
   denumerable collection of fields of arbitrary spin. The present
   arbitrary species set is useful in a library, but every estimate
   is tested on a finite set. Cardinality is a poor case for priority.
   Sections II–III and IV give two different solutions to the
   temperedness issue. The estimate (4.1) on general joint flat
   tests is the relevant condition. The stronger product assumption
   (4.2) on globally defined Euclidean distributions is different.
   The conclusion (4.3) already has the quadratic exponential in the
   number of sites. Theorem 4.1 and (4.5) give the ordered real
   pointwise bound in the forward direction. Section VI explains
   why growth control of a distribution alone does not give that
   bound, even for a smooth density. Reflection and repeated changes
   of arity are classical parts of the method.
4. Yu. M. Zinoviev, [Equivalence of Euclidean and Wightman field
   theories](https://doi.org/10.1007/BF02099461), *Commun. Math.
   Phys.* **174** (1995), 1–27. See [§4, E5 and Theorem
   4.1](https://arxiv.org/pdf/hep-th/9408009). Existence of
   distributional limits in a weak spectral condition at even orders
   leads to an equivalence. TensorOS uses either a seminorm estimate
   on all Schwartz representatives or bounds on specified reflected
   readings. No identification of the two inversion procedures or
   of their test topologies is claimed.
5. P. Kravchuk, J. Qiao and S. Rychkov, [Distributions in CFT II.
   Minkowski space](https://doi.org/10.1007/JHEP08%282021%29094),
   *JHEP* **08** (2021), 094. [Section 9.2, in particular (9.39)
   and notes 85–86](https://arxiv.org/pdf/2104.02090), gives an
   accessible account of the arity issue. The distinction between
   fixed-order regularity and simultaneous bounds at increasing
   orders is essential to the finite-depth argument here.
6. A. Klein and L. J. Landau, [From the Euclidean group to the
   Poincaré group via Osterwalder–Schrader positivity](https://doi.org/10.1007/BF01208260),
   *Commun. Math. Phys.* **87** (1983), 469–484. A covariant
   family of subspaces and reflection positivity give a passage
   to a positive-energy group representation. Reconstruction of
   symmetry through the reflected Hilbert space has clear precedent.
   The weak test equation and the analytic orbit argument here
   work at the level of a specified tensor distribution.
7. S. Takenaka, [On the Orthogonal Functions and a New Formula of
   Interpolation](https://doi.org/10.4099/jjm1924.2.0_129),
   *Jpn. J. Math.* **2** (1925), 129–145. The basis in
   [Newton](../docs/Newton.md) consists of rescaled
   Takenaka–Malmquist functions with real nodes. Neither the disk
   basis nor the finite Blaschke products are a new construction.
   The distinctive part to explain is the use of two bounds for
   the same coefficient functional at a median reflection cut,
   followed by summation in the **total** degree to preserve linear
   order.

8. G. Benfatto, P. Falco and V. Mastropietro,
   [Functional Integral Construction of the Massive Thirring Model](https://doi.org/10.1007/s00220-007-0254-y),
   *Commun. Math. Phys.* **273** (2007), 67–118.
   [Appendix A.1, especially (A.2)–(A.3)](https://art.torvergata.it/bitstream/2108/23727/1/tcmpvlat_corr3.pdf#page=50)
   uses precisely the geometric mean of a collision Taylor bound and
   a decay bound to verify OS II (4.1) from model-specific pointwise
   bounds in two dimensions. This is a strong precedent for the last
   integration step in [DensityEstimate](../TensorOS/DensityEstimate.lean).
   We found it in a targeted search after deriving this implication
   for the general mixed-word hierarchy.

9. M. S. Adamo, Y. Moriwaki and Y. Tanimoto,
   [Osterwalder–Schrader axioms for unitary full vertex operator
   algebras](https://arxiv.org/abs/2407.18222v2), Theorem 3.1 and
   [§3.2, Lemma 3.2](https://arxiv.org/pdf/2407.18222v2#page=22),
   verify a conformal growth condition in two dimensions. The proof
   controls separation after projection onto a direction with a loss
   of order $n^{-2}$ and keeps control nearby. A quantitative
   separating direction already has this direct precedent. Here a
   finite grid of candidate directions is used in four dimensions.
10. C. Bayer and J. Teichmann, [The proof of Tchakaloff's
    theorem](https://doi.org/10.1090/S0002-9939-06-08249-9),
    [Theorem 2](https://arxiv.org/pdf/math/0502473#page=5).
    Finitely many scalar moments can be matched by a finite positive
    atomic measure. A lognormal moment hierarchy and such a quadrature
    explain the finite-order ambiguity of our constant examples.
    Our [proof](../TensorOS/MomentMatching.lean) instead corrects
    finitely many moments algebraically and adds a common positive
    atomic term. The setting is E0–E3. There is no finite-order
    obstruction established here under the cluster axiom.

### Comparing restriction topologies

In OS II (2.6)–(2.8) and §III the translation-reduced variables have
nonnegative relative times. The transform seminorms concern the closed
positive **energy** orthants with spatial Fourier variables unrestricted.
TensorOS starts with compact tests inside the open ordered chamber in
unreduced coordinates and uses the closed **causal** product with
vanishing first momentum. Its inequality for every ambient Schwartz
representative is equivalently a bound by the infimum of the fixed
seminorm over the representatives. This is a quotient estimate.
It entails well-definedness on the image. Normalizing away translations,
changing test classes at the walls and replacing the orthant by a
causal cone are real changes of formulation. Reconstructing the
same class of Wightman partners under the other axioms is different
from identifying the two locally convex spaces. The latter result is
not in the library.

### Two quantitative questions

A reflected point norm bound has an immediate Cauchy–Schwarz consequence
for a vacuum entry. In the [converse estimate](../docs/Growth.md), uniformity matters
when rotating a general configuration into order and integrating
against joint flat tests. The individual ingredients have clear
precedents in OS I Lemma 5.2, OS II (4.5) and Benfatto–Falco–Mastropietro
Appendix A.1. Finding a quantitative separating axis in fixed dimension
is elementary.

The targeted search also paired “linear growth condition” with
“Schwinger functions”, “pointwise”, “coinciding”, “factorial” and
“even”, and separately searched for sampling, reflection and
discrete criteria. It did not locate the following exact combination.
Under the stated joint tensor axioms **without E4**, growth on every
flat test is equivalent to bounded integer scores of finite lists of
ordinary reflected squares, using a specified sequence of moving rational
meshes, unit precision and an arbitrarily slowly diverging cap.
Even an unbounded sequence of passing levels with common constants
suffices. Failure forces divergence on a fixed finite alphabet.
A uniform additive error in the digits gives the same additive bound
for the score. The finite calculation is checked for any complete list.
This is a candidate for a distinct mathematical statement. Its
quantized formulation follows by elementary arguments once the uniform
point and packet bounds are known. We have no proof of priority.

None of these statements makes the factorial condition necessary for
existence of a tempered partner. In particular [the PC-4049 exchange](https://github.com/OpenRSI-Foundation/physics-commons/issues/4234)
and [the priority challenge](https://github.com/OpenRSI-Foundation/physics-commons/issues/13834)
discuss a two-spacetime-dimensional obstruction based on earlier
Wick-series work, including [Smirnov and Soloviev](https://arxiv.org/abs/math-ph/0010001).
No inference about necessity in four dimensions is made here.

## Lean projects and overlap

The following comparisons concern statements in pinned public source
texts. The priority search did not rebuild or certify the other research
projects. The TensorOS reproduction separately checks the exact dependency
graph used by the application and the scalar interface.

* [Osterwalder–Schrader Reconstruction in Lean](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction)
  treats a scalar hierarchy for every positive spatial dimension.
  [Its proof map](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/docs/PROOF_STRUCTURE.md) documents the use of the OS II
  chapters, generated analytic kernels, increasing domains and the
  quantitative theorem. TensorOS shares the classical aim, the
  arity problem and, in the scalar audit, the actual statement types
  and conversion code. Its core proof of continuation uses localized
  modulations, rational interpolation, median cuts and a weak
  affine scale equation. The core has no imports of the scalar
  reconstruction. The optional adapter imports the statement and
  bridges. The [production tests](Production.lean) are for
  three spatial dimensions. They include equivalence with the actual OS II growth
  record. The reverse statement supplies our constructor.
  The fixed PET choice of the separate comparator needs an additional
  identity. The [other](https://github.com/mrdouglasny/os-reconstruction/blob/a63f143281ef1810f6acbf90f6959cf579639f1b/OSReconstruction/Specification.lean) [snapshots](https://github.com/TheorySwampland/osterwalder-schrader-reconstruction--lean/blob/003f25ea9efbaf855445c1edf1850bd6d422876f/OSReconstruction/Specification.lean)
  in the source index have the same SHA-256 for the single file
  `Specification.lean`. This comparison does not imply identical
  proof trees.
* [OS1975SchwingerSystem4D](https://github.com/skimmilk/everything-is-a-lie/blob/176214360c7a2f31312be448c947df1f08a0de44/lean/SymmetryPhysics/Spacetime/Wightman/OS4DReconstruction/OS4DOrdered1975/OS1975Axioms.lean) and
  [os1975_unconditional_reconstruction](https://github.com/skimmilk/everything-is-a-lie/blob/176214360c7a2f31312be448c947df1f08a0de44/lean/SymmetryPhysics/Spacetime/Wightman/OS4DReconstruction/OS4DOrdered1975/OS1975Master.lean)
  are another close four-dimensional scalar precedent. Inspect the
  actual growth quantifier. It tests `prodSchwartz f` belonging to
  the zero-jet subspace and uses a sum of square-family seminorms.
  The TensorOS coordinate hypothesis tests an arbitrary joint member.
  The [tube bridge](https://github.com/skimmilk/everything-is-a-lie/blob/176214360c7a2f31312be448c947df1f08a0de44/lean/SymmetryPhysics/Spacetime/Wightman/OS4DReconstruction/OS4DOrdered1975/OS1975TubeBridge.lean) targets
  `scalarSpinorRep`. The same repository has a
  [mixed-spinor continuation theorem](https://github.com/skimmilk/everything-is-a-lie/blob/176214360c7a2f31312be448c947df1f08a0de44/lean/SymmetryPhysics/Spacetime/Wightman/GeneralDynamicalCPT/MixedSpinorBHW.lean).
  Analytic continuation of already covariant holomorphic data and
  construction from Euclidean functional inequalities are distinct
  tasks.
* **Edwin Boston III, Aperanton** is the closest forward precedent we
  located in Lean. The [generic covariance theorem](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelOSReconstruction4D.lean#L2438-L2484)
  takes holomorphic functions and a transformation law on the Wick
  slice, with a more general representation parameter than a Cartesian
  tensor power. Stopping at this theorem would substantially understate
  the result. A [multichannel system](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L392-L486) with a separate
  time-reflection identity actually yields
  [holomorphic functions and boundary distributions](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10388-L10535),
  [covariance](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L11082-L11168), [locality](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L16631-L16657),
  positivity and Hilbert-space symmetries. See our
  [source and history comparison](aperanton/README.md),
  [independent composition](aperanton/Composition.lean) and
  [Lean report](aperanton/checks.txt). The earliest checked tree with
  the same 550 local sources in the transitive imports is dated
  [16 December 2026](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/commit/4c211eaf46b6c32b4f26ab940fb1336c7a897eaf85c850a9c0d8b7d2a23b7598).
  The four key files are even earlier. A [public push on 18 December](aperanton/README.md#dates-of-pushes-and-public-evidence)
  records a matching tree. We credit this as prior work.
  Its joint compact test domain, quantitative shell estimate, reflected
  generators, required representations, Mellin argument and choice of
  conclusions all matter. No assessment of its entire library or
  mass-gap claims is intended.
* Other adjoining statements include the
  [bounded Euclidean field form route](https://github.com/ethanwsussman/Yang--Mills-LLM-experiment/blob/0507d38d206d678d1fb02133271697bf437178c9/YM4%20Lean/Reconstruction/MinkowskiSpace/WightmanTheoryOfAEuclideanFieldForm.lean)
  with a Hermitian scalar target and the
  [selected stress-trace OS hierarchy](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/checks/CompleteOS.lean).
  A scalar stress trace and a full collection of mixed stress
  components impose different transformation and positivity tests.
  [Douglas, Hoback, Mei and Nissim](https://arxiv.org/abs/2603.15770)
  treat the Euclidean free boson and Glimm–Jaffe axioms.
  [Noguer i Alonso](https://doi.org/10.2139/ssrn.6439344) describes
  a research program. Neither is cited as a priority claim for
  the present implication.
* [TensorWightman v1.0.0](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1)
  supplies the physical record, spectrum, analytic kernel, tube
  boundary estimates, cyclic systems and reflected physical states.
  These are substantial dependencies, as are the statements and proofs
  used by the optional [pc141-tensor client](https://github.com/rgbeast/pc141-tensor/tree/0f2fcd39f77b20be953110fc6179cd248b6613f0).
  The two earlier project records are [#12354](https://github.com/OpenRSI-Foundation/physics-commons/issues/12354)
  and [#13549](https://github.com/OpenRSI-Foundation/physics-commons/issues/13549).
  The [Euclidean application](../applications/README.md) depends on
  both developments and requires additional physical hypotheses.

## Search method and remaining risks

Searches in the literature and on the public web combined
*Osterwalder–Schrader*, *growth condition*, *analytic continuation*,
*even order*, *weak spectral condition*, *diagonal*, *semigroup*,
*spinor*, *tensor*, *interpolation*, *Lean* and *reconstruction*.
I compared the theorem statements and nearby proofs in the sources
linked above. The search also covered public GitHub repositories,
code and Physics Commons records. The saved queries returned 153
distinct public repository names in repository search, 801 distinct
public file URLs in code search and 86 distinct Physics Commons issue
or pull request numbers. These are **search hits**, not counts of
reviewed papers or complete proof audits. Indexing and paging changed
even within a query. The query log records varying totals and duplicate
effects. Unindexed code, recent changes, other languages and different
terminology are major sources of false negatives.

Use `python3 -B audit/check_sources.py` to retrieve the 25
pinned public comparison texts into memory and verify their byte
digests. The source retrieval is optional, needs network access,
and does not enter the Lean verifier. All 25 matched in this review, including the
[additional comparisons](aperanton/Neighbors.md) with the scalar
Wilson problem, density and unitarity results.

The [preprint](../paper/README.md) presents the quantitative
implication, its characterization by real reflected packets, the
reverse construction, the exact range, the identification of Hilbert
spaces, the scalar specialization, sharp Gaussian examples and the
comparison with Aperanton. The library also contains separate results
on [recovery from shrinking probes](../docs/Scan.md).
