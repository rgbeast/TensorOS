# Tensor Osterwalder–Schrader reconstruction and a criterion for factorial growth

[Read the preprint](../paper.pdf) · [Source index](map.md) ·
[Checks and comparison with the literature](../audit/README.md)

Grigory I. Rubtsov · 30 December 2026 · [CC BY 4.0](../LICENSES/CC-BY-4.0.txt)

The identifiers after the proofs link to an index in the PDF. The page
numbers in that index link back to the first use. The [Markdown
index](map.md) links to the corresponding Lean declarations in the
same revision. It uses names as written, omitting enclosing namespaces.

References are numbered in order of first citation. Click a citation
to reach the bibliography. Each entry ends with linked page numbers
that return to every page citing that source. The first reference is
the scalar OSReconstruction project that motivated TensorOS. Sections
1 and 18 explain the generalization and the exact scalar checks.

## Reading paths

| Question | Where to start | Companion notes |
|---|---|---|
| What is assumed and what is reconstructed? | §§1–2, Theorem 2.2 | [Statement](../docs/Statement.md), [contract checks](../audit/Contract.md) |
| Can one recognize factorial growth? | §§3–5, Theorems 3.1, 3.2 and 5.1 | [Capped readings](../docs/Growth.md) |
| Where do holomorphy, the spectrum and the Lorentz law enter? | §§4 and 6–9 | [Proof audit](../audit/Arguments.md) |
| Which Euclidean distributions have Wightman partners? | §§10–11, Theorems 10.1 and 11.2 | [Reverse](../docs/Reverse.md), [Laplace tests](../docs/Laplace.md) |
| How are states and translations identified? | §12, Theorem 12.1 | [Dynamics](../docs/Dynamics.md), [unitary](../docs/Hilbert.md) |
| Can one start with compact probes or real multiplets? | §§13–14, Theorems 13.2 and 14.1 | [Compact tests](../docs/Compact.md), [Cartesian realization](../docs/Cartesian.md) |
| Which hypotheses distinguish the two Lean constructions? | §15, Theorem 15.1 and §17, Corollary 17.2 | [Gaussian products](../docs/Gaussian.md), [coefficient cost](../audit/aperanton/Lift.md#arbitrary-finite-combinations-of-physical-words) |
| What did Aperanton already prove and how do the physical systems compare? | §§16–17, Theorems 16.1, 17.1 and 17.3 | [Earlier proof chain](../audit/aperanton/README.md), [distributions](../audit/aperanton/Equivalence.md), [representations and fields](../audit/aperanton/GNS.md) |
| Which scalar statements are checked? | §18 | [Scalar comparison](../comparison/README.md) |

The paper focuses on reconstruction and growth. The later
[results on shrinking products and single comparisons](../docs/Scan.md)
and the [PC-141 client](../applications/README.md) have separate notes.
The latter requires substantial additional physical assumptions.

## Build and check

From the repository root, use Python 3.10 or newer, XeLaTeX and the
packages listed in [main.tex](main.tex). The fonts are TeX Gyre
Pagella, TeX Gyre Pagella Math, Lato and DejaVu Sans Mono. The PDF
check additionally uses the Python package `pypdf`.

```sh
./paper/build.sh
python3 -B paper/check_pdf.py
```

The build is offline. It writes work files under `.work/paper/` and
replaces `paper.pdf` and `paper/map.md` after the final pass.
[references.py](references.py) checks citation keys against the
bibliography and resolves each named Lean declaration to one source
location. It also typesets Table 2 in §18.4 from the five saved
kernel replay reports. The manuscript build does not run Lean.

[check_pdf.py](check_pdf.py) reads the resulting PDF, checks
internal destinations and return paths, verifies first-citation
order and matches the return pages of each bibliography entry to
the actual citations in the PDF. It also verifies the external URL
list and the Lean line index without contacting the linked sites.
Exact PDF bytes may vary with the typesetting environment.

These tests concern navigation and source references. They cannot
establish equivalence of the prose with the formal statements. Use
[the main verifier](../verification/README.md) for the theorems and
[the optional comparison](../audit/aperanton/README.md#reproduction)
for the results involving Aperanton.
