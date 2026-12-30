# Optional PC-141 application

[PC141OS.lean](PC141OS.lean) is a separate client of TensorOS and
[pc141-tensor v0.1.0](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/README.md).
It is outside the ordinary TensorOS import graph. The combined
[verification](../verification/README.md) adds the application and
the declarations it uses from the published project.

## What has to be supplied

Start with a Schwinger hierarchy in the [reconstruction range](../docs/Statement.md).
One can use `SchwingerRange.ofGrowth` or `SchwingerRange.ofTests`.
The inverse of `tensorEquiv` defines `x.kernels`. Choose a rank-two
species and supply the following conditions on those kernels.

* `stress ht x` is [`LowOrders`](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/PC141LowOrders.lean).
  The stress tensor must satisfy the symmetry, conservation and local
  charge identities of the published theorem. In particular, the
  normalized local time translations must act on the generating family.
* `spinCut ht x δ` is the published spin-two threshold. For $\delta>0$,
  `spin_iff` identifies it with vanishing of the timelike spin-two
  measure on $(0,\delta)$ in a representing model, under the stress
  assumptions. See the [observation theorem](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/observations/PC141SpinCut.lean).

This is an application of the conditional transfer in
[Physics Commons PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141).
The calculation does not construct a Yang–Mills continuum hierarchy,
identify a renormalized stress tensor in it or prove a positive spin-two
cut. A general rank-two entry need not have the required charge.

## What the client proves

* `from_euclidean` produces a cyclic model, a full Wick pairing and
  unitary uniqueness. `in_every_model` transfers the result to any
  representation matching the recovered data. The published
  [`Gap M δ`](https://github.com/rgbeast/pc141-tensor/blob/0f2fcd39f77b20be953110fc6179cd248b6613f0/PC141Tensor.lean) includes the invariant
  mass exclusion, energy exclusion, Hamiltonian lower bound on the
  vacuum complement and the spectral conclusion. Its physical lower
  bound is **$\delta/2$**.
* `variational_bound` yields the entirely Euclidean consequences
  $m_s\ge\delta/2$ and $q_s\le e^{-s\delta/2}$ for all $s>0$,
  with the [packet variational quantities](../docs/Threshold.md).
* Under the stress assumptions and nontriviality, `exact_edges`
  identifies $m=m_s$ with the lower edge of the physical Hamiltonian
  spectrum and gives the entire spectrum $[m,\infty)$. The least probe
  mass $\Delta$ obeys $m\le\Delta\le2m$. This allows $m=\Delta=0$.
* `second_order` and `fourth_order` use the preservation of finite
  truncations to transfer the cut and stress assumptions, respectively.
  The comparisons use exact Euclidean readings of a fixed countable
  set of ordered probes. `germ_transfer` also accepts the
  [integer agreement criterion](../docs/Germs.md) through order four.
  If one such theory has a gap of at least $b$, the other has a gap
  of at least $b/2$. Both must belong to the reconstruction range.

## A nontrivial example

[`free_saturation`](PC141OS.lean) transports the published massive free
scalar with its rank-two stress tensor through the reverse construction.
For each $m>0$ it gives a nontrivial Euclidean hierarchy with probe
mass set $[2m,\infty)$ and $q_s=e^{-sm}$ at every step. `optimal`
shows that no larger universal coefficient than $1/2$ works in the
diagonal Euclidean gap inequality. This proves sharpness within the
class under consideration. It supplies no information on which value of
$\Delta/m$ is realized by a particular interacting theory.
