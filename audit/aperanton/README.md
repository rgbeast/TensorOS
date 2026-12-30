# A closer comparison with Aperanton

[Edwin Boston III, ClayMasterAssembly4D](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/tree/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957)
contains a substantial earlier formalization of multichannel OS
reconstruction. It is the closest comparison we found in Lean for the
forward implication. We checked both the mathematics of the interface
and the proof terms of a selected chain. This audit makes no assessment
of a Yang–Mills construction, the unrelated portions of this repository
or a physical mass gap.

**Direct comparison in Lean.** [Equivalence](Equivalence.md) proves the
identification on all channels, the canonical projection, the unitary
map and the converse formulas for distributions. [The GNS comparison](GNS.md)
identifies the canonical packet map onto the whole OS space and
compares the Poincaré actions and the closed field operators. [Lift](Lift.md)
characterizes exactly when prescribed words in the four distinguished
types of channels extend to a system and gives three separating
examples. The [physical comparison](Lift.md#arbitrary-finite-combinations-of-physical-words)
allows a different system and different observables at each order.
[Reproduction](#reproduction) explains how to repeat both
checks. [Other scalar and multichannel statements](Neighbors.md)
compare the scope of the density, unitary and gap results in the
adjacent developments.

**Consequences for attribution.** The generic theorem about tensor
covariance of a given holomorphic family is only part of this precedent.
Boston also constructs the holomorphic functions from Euclidean data,
takes tempered boundary values, proves positivity and locality and
assembles the symmetries on a Hilbert space. The hypotheses impose
substantial structure. So do ours. Priority for a Lean proof of
“tensor reconstruction”, for the reflection or doubling idea, or for
recovering the physical rotation law is an unsuitable claim for TensorOS.

## What was dated

All links to source code below pin the 25 December 2026 revision
`ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957`. Git identifiers in the Aperanton repository have 64
hexadecimal digits. Dates in the following table are Git committer timestamps in
UTC. They do not certify a date of first public visibility.

| Record | What can be checked |
|---|---|
| [13 December, 05:00:25](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/commit/a78876abeea9789dc6d1d569c75edcfffbf5eeeaad467d41c7a05b94cf80a2f8) | The committed ZIP includes the four main sources and 79 of the 91 source modules selected for our replay, byte for byte. Twelve selected modules are absent. |
| [13 December, 05:04:51](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/commit/021377b4d3f6c2a15e143dddee14ce48701ff7ef99a5f75c7f034b29b2d7c2e2) | All 1,011 modules in the ZIP agree with the unpacked tree. Relative to the final direct and indirect imports of the Glaser file, 84 files are absent and two differ. |
| [16 December, 07:07:37](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/commit/4c211eaf46b6c32b4f26ab940fb1336c7a897eaf85c850a9c0d8b7d2a23b7598) | Earliest tree in the comparison matching all 550 sources from that import closure, including all 91 selected files. |
| [25 December, 16:59:15](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/commit/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957) | Pinned source tree used for checking, with 2,502 files of the form `Aperanton/Name.lean`. |
| 29 December, 11:51:18 | Earliest local TensorOS commit `b56f304`. The separately developed TensorWightman library supplies many physical lemmas. |

The external [ROOTS table](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/timeline/ROOTS.tsv)
gives earlier author-side dates at UTC−05:00. Rows 536, 540, 575 and 654
give 21, 22, 23 and 27 November respectively for entry of the four
modules. The latter three files list 29 November as their last change.
We distinguish these author records from the trees we could check.
The early ZIP does not by itself establish a self-contained build.
The absent selected files comprise nine `Mellin*` modules,
`MollifiedCurve`, `SymmetricJet` and `SymmetricJetGroup`.
Neither a working early tree nor the full later package is required for
the conservative attribution above.

[check_history.py](check_history.py) compares [30 trees](history.tsv)
with the final tree and checks the ZIP, including its Git blob ID and
the SHA-256 of the ZIP bytes. For the pinned revision, simple one-line
import scanning is checked against scanning after comment and string
removal on every reachable file. This dates the **textual library**
of the chosen module, with external packages excluded. It does not
establish the earliest possible dependency list, a theorem of
minimality or the contents of private work.

### Dates of pushes and public evidence

We also compared [GitHub activity](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/activity)
with the public [repository events](https://api.github.com/repos/edwinboston1-svg/Clay-Complete-Yang-Mills-III/events?per_page=100)
on 30 December. The [excerpts](activity.tsv) contain 29 main branch
updates and 14 matching events marked `public: true`. Each matched
event was checked by repository, branch, push ID, time and both Git
identifiers. A dash means there was no corresponding record in this
event feed, which is incomplete and
[expires](https://docs.github.com/en/rest/activity/events).

| UTC | Evidence |
|---|---|
| 13 December, 05:00:29 | Public push event `30066053480` for the ZIP. |
| 13 December, 05:27:20 | Public push event `30050592411` for a [tree with the four files](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/commit/45bb3ac31d91cc48be6ed0fbca5f8106ab5e1c297d3c2d9ef28b13cff3a2534b). |
| 16 December, 07:08:46 | Branch update `54958683298` to the first tree matching the entire import closure. The activity record itself has no visibility field. |
| 18 December, 19:58:18 | Public push event `30737377027` from that tree to [another complete match](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/commit/142930541d48a479a1df930b7ddf43562e6b7e211f77184eed89e69a724716e3). |

Thus **by 18 December** we have explicit evidence of a public push of
the matching library. First visibility could have been earlier.
These are observations of GitHub metadata, without a trusted
timestamping service. The same selected text occurred before the
TensorOS pilot. This conclusion does not depend on treating the
author's November dates as publication dates.

## What the external theorem assumes

Write $M_n(a;f)$ for a Euclidean distribution with channel word $a$.
Throughout, $n$ counts fields and $m=n-1$ counts successive differences
at positive arity.

* [Test space](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/ClayMillenniumSpec4D.lean#L151-L180).
  The functionals are complex linear on joint Schwartz tests supported
  in a bounded region with some strictly positive pair separation.
  A test is allowed to depend on all events jointly. This domain is the
  compact part away from coincidences, strictly more restrictive as a
  domain than vanishing jets. The continuity input is an $L^1$ estimate
  on shells.
* [Multichannel OS hypothesis](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelOSReconstruction4D.lean#L3297-L3370).
  The label set at this level is a parameter. There are signs of
  square one, normalization, translation invariance, a fixed-word bound
  on each shell and positivity of the real part of a Gram sum. The
  coefficients are complex. Its generators are
  [chains of real-valued one-site tests](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/OffDiagOSDatum4D.lean#L101-L127)
  in strictly separated positive time slabs, with independent lengths
  and channel words. The left channels are reversed and their parity
  signs are multiplied. Compare TensorOS joint positive-time packets
  and full complex matrix positivity.
* [Additional system data](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L392-L486). The actual constructor
  uses `FullChannelIdx4D`, including the scalar, pseudoscalar,
  rank-two and rank-four tags and
  [additional channels](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelWightmanAndEMT4D.lean#L130-L158).
  There is a scalar identification, reality on real tests, permutation
  covariance, parity-compatible expansion in bases of finite-dimensional
  sectors, real rotation covariance on those bases, and compatible
  complex representations. The general sectors admit more representation
  data than plain tensor powers. The scalar, pseudoscalar, stress and
  curvature representations have prescribed entries. Holomorphy in the
  complex 01 boost parameter is an explicit hypothesis.
* [Time reflection](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10388-L10419) is supplied separately to the
  kernel. One also has $C_\alpha\ge1$ and nonnegative integral
  $p_\alpha$ and, on every Euclidean shell of separation $\delta>0$,

$$
 |M_n(a;f)|\ \le\
 \Big(\prod_j C_{a_j}\Big)(n!)^2
 \left(1+\delta^{-\sum_j p_{a_j}}\right)\int |f|.
$$

  This estimate is uniform in the radius. The
  [construction from more detailed data](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGoodEventAndContinuumSynthesis4D.lean#L1840-L1879)
  also has a shell growth premise. The scalar predicate
  [`SatisfiesOSLinearGrowth`](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/OSReconstructionAndJost4D.lean#L83-L94)
  uses another seminorm formulation. It should not be substituted for
  the premise of the multichannel construction. There is no gap,
  clustering or Lorentzian Wightman model among the arguments of our
  [composition check](Composition.lean).

## Which conclusions really compose

The following references identify several of the essential steps.
The first two columns of a comparison by theorem names alone miss that
all these steps can refer to the **same** system, tube kernel and
boundary family. [Composition.lean](Composition.lean) checks precisely
that point.

| Stage | Evidence and quantifiers |
|---|---|
| OS Hilbert space and cone | [`mc_cone_all` and `mc_coneDecay`](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L3386-L3530) use the multichannel system. No separate time-reflection proof is needed at this step. |
| Continuation | [`mcWordSys_tubeHyp`](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L4703-L4742) feeds a Mellin argument. Compare the exponent in [`mellinBd`](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MellinDoubling.lean#L119-L133), [doubling](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MellinDoubling.lean#L682-L751), [`contK`](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MellinContinuation.lean#L339-L345) and the [window integral](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MellinTube.lean#L469-L498). This differs from the rational disk interpolation in TensorOS. |
| Full tube | [Construction and bounds](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10388-L10456) produce scalar-valued holomorphic functions for mixed words on the entire open difference tube. [Boundary control](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/OffDiagTubePolyBoundAndLocality4D.lean#L66-L84) is polynomial at bounded imaginary heights, per word. |
| Ordered Wick pairing | [`mcTubeKernel_bridge_and_integrable`](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L5703-L5718) includes absolute integrability. In the client `ordered`, the chronological condition is checked where the test is nonzero. |
| Tempered boundary | [`boundaryDistOfTubeMixed_zero_and_shift`](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelWightmanAndEMT4D.lean#L1184-L1208) includes degree zero and convergence against every joint Schwartz test. The displayed limit adds the same $i\varepsilon\eta$ to every successive difference with $\eta$ strictly future. |
| Covariance | [Wick covariance](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10748-L10785), [tube and boundary](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L11082-L11168). The proof uses [`global_so13_tensor_tube_covariance`](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelOSReconstruction4D.lean#L2438-L2484) and the [bounded-height transfer](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelContinuumDischarges4D.lean#L438-L470). The separate [global polynomial version](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelOSReconstruction4D.lean#L2730-L2753) has stronger growth premises. Covariance in the client uses arbitrary mixed basis words. |
| Locality and positivity | [Spacelike interchange](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L16631-L16657) applies to all channel words and Schwartz tests spacelike wherever nonzero. [Borchers positivity](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10479-L10496) concerns that same boundary family. |
| Hilbert space | [Lorentz laws](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L12624-L12665) and [Poincaré laws](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelOSReconstruction4D.lean#L3150-L3187) give a norm-one invariant vacuum and translation continuity. The [linear isometry](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean#L10497-L10535) from the GNS space into the OS space sends the vacuum to the vacuum and intertwines real time with the sign $-t$. Surjectivity is not part of this isometry statement. |

The [Bochner measure and shell theorem](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/MultiChannelOSReconstruction4D.lean#L1297-L1405) uses a
positive gap and a uniqueness hypothesis for a stronger conclusion.
Its ordinary cone argument uses the isometry and OS cone information.
It would be misleading to infer from the stronger theorem that
multichannel spectral support requires a gap. We make no claim of
priority on that basis.

## How much of the external code was checked?

There are two independent steps in this audit. The first builds
[Composition.lean](Composition.lean) with no TensorOS, TensorWightman or
OSReconstruction sources or objects available. The second imports both
developments to compare conclusions. Neither is imported by TensorOS.

For the first step we selected 52,467 literal source lines across 91
modules out of the 550 in the import closure. These 91 files have
133,063 lines in full. In the main Glaser module we retained 16,288 of
27,287 lines. The reconstruction client instantiates the resulting
theorems on the same arguments. The procedure deliberately does **not**
assume an assertion because it appears in a README, probe list, theorem
name, or later package theorem.

* [chain.tsv](chain.tsv) gives the topological order, file hashes,
  line ranges, replacement imports and hashes of generated Lean files.
  [check_chain.py](check_chain.py) checks the source list and both sets
  of file hashes. It removes unrelated declarations and changes the
  import environment. It preserves original line positions in each
  selected proof. There are no added hypotheses, axiom stubs or edited
  proof bodies.
* For each generated file we use Lean's module system with public
  imports and exposed public sections. We lift only actual transitive
  imports from Aperanton. A small common import module is generated
  from [mathlib.txt](mathlib.txt). [opens.txt](opens.txt) restricts 42
  original namespace openings to names present in these selections.
  In two modules, `OSBorchersPositivityAndWightmanTarget4D` and the
  Glaser module, we also restore locally the original
  [private simp lemma](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957/Aperanton/ClayMillenniumSpec4D.lean#L64-L66)
  proved by reflexivity. A legacy file exported its simp effect. The
  module system hides that private lemma. The generated headers, including
  this adjustment, are included in the projected hashes.
* The extraction uses options including `backward.privateInPublic=true`
  with its warning disabled, and disables lint on external files. These
  affect source processing and diagnostics. A check of exact upstream
  elaboration, warnings or an unchanged Lake build would require a
  separate test. The proof check here concerns the **selected declarations
  in this import environment**.
* The six composition theorems and 23 further endpoints have
  [recorded axiom lists](checks.txt). The kernel then replays the ten
  safe client declarations (seven theorem declarations counting generated
  ones) and the 3,332 external declarations reached from their proof
  terms and types. The replay reads private parts as well as public
  objects. Mathlib and base imports are trusted. A transitive check
  permits only `propext`, `Classical.choice` and `Quot.sound`. The
  additional endpoint probes do not add roots to the composition replay.
  No claim about every theorem in the original files follows.

## Which proofs use the missing files?

[Footprint.lean](Footprint.lean) follows constants in types and values,
including the same inductive closure as the main verifier. It works
on the public and private parts of the **compiled selection**. The
[full table](footprint.tsv) records counts by module and by root, with
one column for the composition as a whole. The [summary](footprint.txt)
includes totals for all 29 named checks. The columns below exclude
Mathlib, the Lean base and declarations of the client itself.

| Root in the composition client | Aperanton modules | Aperanton declarations | Modules absent from early ZIP |
|---|---:|---:|---:|
| Ordered Wick pairing | 81 | 2,310 | 12 |
| Tempered boundary | 83 | 2,476 | 12 |
| Lorentz covariance | 86 | 2,654 | 12 |
| Locality | 88 | 2,792 | 12 |
| Positivity | 85 | 2,764 | 12 |
| Poincaré action and OS isometry | 89 | 3,226 | 12 |
| All declarations of the composition client | 91 | 3,332 | 12 |

Every selected module contributes to the last row. Every one of the
six results on the constructed family uses all twelve missing modules.
This is already true of the actual kernel `mcSystemTubeKernel`.
In contrast, `global_so13_tensor_tube_covariance` for a given family
uses eight modules and `basis_tube_lorentz_cov` uses 21. Neither
reaches any of the twelve. This is a reason to distinguish having
a rotation argument from having the whole analytic construction.
It does not imply that any particular file is indispensable in every
proof, or that an early file with zero such dependencies could be
compiled in its original import environment.

The inventory also performs a **wider kernel replay**. It loads all
4,576 safe declarations in the 91 selections and the composition
client as roots, including 3,531 theorem declarations. The generated
prelude contains only imports. The new check rejects any axiom in
these modules, any dependency on an unsafe or partial declaration,
and any extra base axiom besides the three allowed above. It lists
all eight compiler helpers marked partial with suffix `._unsafe_rec`.
Their names, module locations and flags are in the report. They are
executable auxiliaries outside the safe dependency closure. None
of them is a theorem or a root of the replay. The same caveats about
module selection and imports apply to this wider check.

## Reproduction

Run from the root of TensorOS. The source-history step requires Python
3.10 or newer and network access, or the offline inputs described by
`check_history.py --help`. The script uses public GitHub API requests.
Anonymous rate limits can interrupt the history check. A build from an
already downloaded source archive does not require a history request.

```sh
python3 -B audit/aperanton/check_history.py --remote
python3 -B audit/aperanton/check_activity.py --remote
python3 -B audit/aperanton/check_chain.py --remote --prepare-only
```

For checking Lean set `LEAN_ENV` as in
[verification](../../verification/README.md). A Linux system with
bubblewrap and permitted user namespaces is required by the checking
scripts. External code is compiled in a new sandbox with the source,
toolchain and shared Mathlib mounted read-only, with networking disabled
and only its own output writable. No external module is linked into
the core verifier. Each command prints its isolated work directory
under `.work/aperanton-review`. The only upstream sources used by the
build command are those of the pinned revision. One may substitute
`--source path/to/source.tar.gz` or `--source path/to/checkout` for
`--remote`.

To check the selected source chain, remove `--prepare-only`. To check
the comparison as well, first build the TensorOS core following the
[verification instructions](../../verification/README.md). Then use
the exact directory printed by the first command in place of the
illustrative `chain-XXXXXXXX` below.

```sh
python3 -B audit/aperanton/check_chain.py --remote
python3 -B audit/aperanton/footprint.py --chain .work/aperanton-review/chain-XXXXXXXX
python3 -B audit/aperanton/compare.py --chain .work/aperanton-review/chain-XXXXXXXX
```

If TensorWightman was reused, pass its `.lake/verify` directory with
`--tensor-cache` to the `compare.py` command. The source and its compiled
objects must be trusted outputs of the stated builds. The comparison
uses a new directory, with the prior libraries mounted read-only.
It expects an exact match with [comparison.txt](comparison.txt).
Its replay roots are all declarations of the 90 comparison modules,
including generated ones. The 446 explicit axiom queries are a
separate check. In contrast, the first replay roots the composition
client alone. The intermediate [inventory](footprint.py) repeats the
wider replay and matches its text and table. The optional
`--inventory-only` flag skips that replay and prints the counts for
inspection only.

The history and activity checks are independent of both builds.
[check_activity.py](check_activity.py) without flags only checks the
table against [history.tsv](history.tsv). With `--remote` it additionally
checks the first 100 entries of the two rolling feeds at the time of
the request. It will cease to match once the relevant entries expire.
One can instead use `--activity FILE --events FILE` with saved responses
from the [activity API](https://api.github.com/repos/edwinboston1-svg/Clay-Complete-Yang-Mills-III/activity?per_page=100)
and events API. The public excerpts omit actors and unrelated records.
