module

public import PC141SpinCut
public import TensorOS.GermCode
public import TensorOS.ChangeStep

@[expose] public section

/-!
# From Schwinger distributions to the conditional PC-141 gap theorem

The stress residuals and spectral cut below refer to the distributions
read by the universal ordered test sequences. The finite-order lemmas
do not assert that low-order data alone construct the entire theory.
-/

noncomputable section
open Function Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate ENNReal
open TensorWightman TensorWightman.QFT TensorWightman.QFT.Reconstruction
open TensorWightman.QFT.ComponentData
open TensorWightman.QFT.JointVacuum (Model)
open SpinGap.Pilot.Covariance (ranks)

namespace TensorOS.Application
open PC141.Tensor
open Fields (Index)
variable {Tag : Type} {r : Tag → ℕ} {t : Tag} {ht : r t = 2} {δ s : ℝ}
    {x y : SchwingerRange r} {M : Model (TensorLabels.Space r)}

def stress (ht : r t = 2) (x : SchwingerRange r) :=
  LowOrders ht x.kernels

def spinCut (ht : r t = 2) (x : SchwingerRange r) (δ : ℝ) :=
  PC141.Tensor.Threshold ht x.kernels δ

theorem fourth_order (ht : r t = 2) (h : x.SameProbes y 4) :
    stress ht x ↔ stress ht y :=
  ⟨fun q => LowOrders.transfer q h.through,
    fun q => LowOrders.transfer q (SameThrough.symm h.through)⟩

theorem second_order (ht : r t = 2) (h : x.SameProbes y 2) :
    probeMass ht x.kernels = probeMass ht y.kernels ∧
      ∀ δ, spinCut ht x δ ↔ spinCut ht y δ :=
  PC141.Observations.cut_through_two ht h.through

theorem spin_iff (q : stress ht x) (hm : Represents x.kernels M) (hd : 0 < δ) :
    spinCut ht x δ ↔
      PC141.Observations.spinIn hm (((low_orders_iff x.axioms).mp q).1) (Ioo 0 δ) = 0 :=
  PC141.Observations.cut_equivalence hm _ hd

theorem in_every_model (q : stress ht x) (hd : 0 < δ) (c : spinCut ht x δ)
    (hm : Represents x.kernels M) : Gap M δ := by
  obtain ⟨hq,hc⟩ := (low_orders_iff x.axioms).mp q
  exact in_model hm hq hc hd c

theorem from_euclidean (q : stress ht x) (hd : 0 < δ) (c : spinCut ht x δ) :
    ∃ M : Model (TensorLabels.Space r), FullBoundary x.val x.kernels ∧ Represents x.kernels M ∧
      Gap M δ ∧ ∀ N : Model (TensorLabels.Space r), Represents x.kernels N →
        ∃! U : M.Space ≃ₗᵢ[ℂ] N.Space, Model.Intertwines (M := M) (N := N) U := by
  obtain ⟨hq,hc⟩ := (low_orders_iff x.axioms).mp q
  obtain ⟨M,hm,_,_,g,hu⟩ := from_distributions x.axioms hq hc hd c
  exact ⟨M,x.boundary,hm,g,hu⟩

theorem variational_bound (q : stress ht x) (hd : 0 < δ) (c : spinCut ht x δ)
    (hs : 0 < s) :
    ENNReal.ofReal (δ/2) ≤ Threshold.energy x.val s ∧
      Threshold.envelope x.val s ≤ Real.exp (-(s*(δ/2))) := by
  have hg := (in_every_model q hd c x.axioms.represents).energy
  have h := (x.boundary.gap x.axioms hs (δ/2)).mp hg
  exact ⟨(Threshold.energy_iff x.property.1.basic hs _).mp h,
    (Threshold.grid_iff x.property.1.basic hs _).mp h⟩

/-- Any identified Hamiltonian edge agrees with the Euclidean supremum. -/
theorem identifies (hm : Represents x.kernels M) (hs : 0 < s) {m : ℝ}
    (hp : 0 ≤ m) (hb : bounds M = Iic m) :
    Threshold.energy x.val s = ENNReal.ofReal m := by
  have he (b : ℝ) : ENNReal.ofReal b ≤ Threshold.energy x.val s ↔ b ≤ m := by
    rw [← Threshold.in_model x.boundary x.axioms hm hs b,M.data.energy_gap_iff]
    change b ∈ bounds M ↔ b ∈ Iic m
    rw [hb]
  exact le_antisymm (Threshold.le_of_thresholds fun b _ h =>
    (ENNReal.ofReal_le_ofReal_iff hp).mpr ((he b).mp h)) ((he m).mpr le_rfl)

/-- The physical endpoint is measured on the original Euclidean side.
The two-point spin edge remains a separate quantity. -/
theorem exact_edges (q : stress ht x) (he : Excited x.kernels)
    (hm : Represents x.kernels M) :
    ∃ m Δ : ℝ, (∀ s : ℝ, 0 < s → Threshold.energy x.val s = ENNReal.ofReal m) ∧
      physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} ∧
      IsLeast (probeMass ht x.kernels) Δ ∧
      (∀ b : ℝ, 0 < b → (spinCut ht x b ↔ b ≤ Δ)) ∧
      0 ≤ m ∧ m ≤ Δ ∧ Δ ≤ 2*m ∧ (0 < m ↔ 0 < Δ) := by
  obtain ⟨hq,hc⟩ := (low_orders_iff x.axioms).mp q
  obtain ⟨m,Δ,hb,hu,hΔ,hd,hp,hr⟩ := exact_spectrum hm hq hc he
  exact ⟨m,Δ,fun _ hs => identifies hm hs hp hb,hu,hΔ,hd,hp,hr⟩

/-- Fourth-order agreement on the ordered compact dictionary is enough
to transfer a positive lower bound up to the factor two. -/
theorem half_transfer (q : stress ht x) (h : x.SameProbes y 4)
    {b : ℝ} (hs : 0 < s) (hb : ENNReal.ofReal b ≤ Threshold.energy x.val s) :
    ENNReal.ofReal (b/2) ≤ Threshold.energy y.val s := by
  have hx := (Threshold.physical x.boundary x.axioms hs b).mpr hb
  have ht : b ∈ bounds x.axioms.reconstruct :=
    (x.axioms.reconstruct.data.energy_gap_iff b).mp hx
  have hu := half_bound x.axioms.represents y.axioms.represents h.through q ht
  exact (Threshold.physical y.boundary y.axioms hs _).mp
    ((y.axioms.reconstruct.data.energy_gap_iff _).mpr hu)

/-- A tail comparison of integer readings around one configuration at each
order suffices to transfer the fourth-order stress assumptions and the gap
bound. The precision increases along the array of readings. -/
theorem germ_transfer (q : stress ht x) {a : ∀ n, Laplace.Germ.Chamber n}
    (h : SchwingerRange.SameCode a x y 4) (hs : 0 < s) :
    stress ht y ∧ (∀ δ, spinCut ht x δ ↔ spinCut ht y δ) ∧
      ∀ b : ℝ, ENNReal.ofReal b ≤ Threshold.energy x.val s →
        ENNReal.ofReal (b/2) ≤ Threshold.energy y.val s := by
  have hh : x.SameProbes y 2 := fun {_} hn => h.probes (hn.trans (by decide))
  exact ⟨(fourth_order ht h.probes).mp q,(second_order ht hh).2,
    fun _ => half_transfer q h.probes hs⟩

/-- The published free scalar field with its rank-two stress tensor gives
an entire Euclidean hierarchy saturating the exponential estimate. -/
theorem free_saturation {m : ℝ} (hm : 0 < m) :
    ∃ x : SchwingerRange ranks, stress Free.rank x ∧ Excited x.kernels ∧
      (∀ b : ℝ, 0 < b → (spinCut Free.rank x b ↔ b ≤ 2*m)) ∧
      probeMass Free.rank x.kernels = Ici (2*m) ∧
      (∀ s : ℝ, 0 < s → Threshold.energy x.val s = ENNReal.ofReal m ∧
        Threshold.envelope x.val s = Real.exp (-(s*m))) ∧
      ∃ M : Model (TensorLabels.Space ranks), Represents x.kernels M ∧ Gap M (2*m) ∧
        physicalSpectrum M = {z | z.im = 0 ∧ m ≤ z.re} := by
  obtain ⟨D,w,q,c,hx,ht,hp,M,hM,_,_,g,b,u,_⟩ := Free.saturation hm
  let x := tensorEquiv ranks ⟨D,w⟩
  have hk : @x.kernels = @D := congrArg (fun y : WightmanRange ranks => @y.val)
    ((tensorEquiv ranks).symm_apply_apply ⟨D,w⟩)
  have hd : Represents x.kernels M := by rw [hk]; exact hM
  refine ⟨x,?_,?_,?_,?_,?_,M,hd,g,u⟩
  · unfold stress
    rw [hk]
    exact (low_orders_iff w).mpr ⟨q,c⟩
  · rw [hk]; exact hx
  · unfold spinCut
    rw [hk]
    exact ht
  · rw [hk]; exact hp
  · intro s hs
    have he := identifies hd hs hm.le b
    exact ⟨he,Threshold.envelope_eq x.property.1.basic hs hm.le he⟩

theorem optimal {m : ℝ} (hm : 0 < m) :
    ∃ x : SchwingerRange ranks, stress Free.rank x ∧ Excited x.kernels ∧
      spinCut Free.rank x (2*m) ∧ ∀ s : ℝ, 0 < s →
        GridGap x.val s m ∧ ∀ c : ℝ, 1/2 < c → ¬GridGap x.val s (c*(2*m)) := by
  obtain ⟨x,q,e,h,_,k,_⟩ := free_saturation hm
  refine ⟨x,q,e,(h _ (by positivity)).mpr le_rfl,fun s hs => ?_⟩
  have he (b : ℝ) : GridGap x.val s b ↔ b ≤ m := by
    rw [Threshold.energy_iff x.property.1.basic hs,(k s hs).1,
      ENNReal.ofReal_le_ofReal_iff hm.le]
  refine ⟨(he _).mpr le_rfl,fun c hc hg => ?_⟩
  have hu := (he _).mp hg
  nlinarith [mul_lt_mul_of_pos_right hc hm]

end TensorOS.Application
