module

public import TensorOS.SlabTotal
public import TensorOS.ConnectedStates

@[expose] public section

/-!
# Vacuum, positive translations and the range of a comparison map
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS.CompactOS
open MeasureTheory Separated Metric
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

variable {X : Distributions r} {s : ℝ}

def empty (r : Tag → ℕ) : Chain r :=
  ⟨0,Fin.elim0,⟨⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i⟩,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i⟩⟩

theorem empty_packet (r : Tag → ℕ) : (empty r).packet = emptyPacket r := by
  have he : (empty r).slab.test = unitTest := by
    let : IsEmpty (Fin (empty r).size) := ⟨Fin.elim0⟩
    apply SchwartzMap.ext
    intro x
    rw [Slab.test,product_apply,Finset.prod_of_isEmpty]
    rfl
  unfold Chain.packet emptyPacket
  congr

def Window.later (p : Window n) (hs : 0 ≤ s) : Window n where
  low k := p.low k + s
  high k := p.high k + s
  positive k := add_pos_of_pos_of_nonneg (p.positive k) hs
  nonempty k := add_le_add_left (p.nonempty k) _
  separated i j h := add_lt_add_left (p.separated i j h) _

def Slab.later (p : Slab n) (hs : 0 ≤ s) : Slab n where
  window := p.window.later hs
  f i := JointVacuum.translateTest (time s) (p.f i)
  compact i := (p.compact i).comp_homeomorph (Homeomorph.subRight (time s))
  real i v := p.real i (v - time s)
  inside := by
    intro i v hv
    have h := p.inside i (v-time s) hv
    rw [Pi.sub_apply,time_time] at h
    exact ⟨le_sub_iff_add_le.mp h.1,sub_le_iff_le_add.mp h.2⟩

def Chain.later (a : Chain r) (hs : 0 ≤ s) : Chain r := ⟨a.size,a.labels,a.slab.later hs⟩

theorem Chain.later_packet (a : Chain r) (hs : 0 ≤ s) :
    (a.later hs).packet = a.packet.later s hs := by
  have he : (a.slab.later hs).test = shiftTest (time s) a.slab.test := by
    apply SchwartzMap.ext
    intro x
    rw [Slab.test,product_apply,shiftTest,JointVacuum.translateTest_apply,Slab.test,product_apply]
    rfl
  unfold Chain.packet Chain.later Packet.later Packet.shift
  congr

def laterMap (n : ℕ) (hs : 0 ≤ s) : chamber n →L[ℂ] chamber n :=
  ((JointVacuum.translateTest (fun _ : Fin n => time s)).comp
    (chamber n).subtypeL).codRestrict (chamber n)
      fun f => shift_support (by rwa [time_time]) f.property

variable (e : E2 X) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A positive translation identity on slab generators holds on joint packets. -/
theorem shift_identity (U V : e.Space →L[ℂ] H) (hs : 0 ≤ s)
    (h : ∀ a : Chain r, U (e.vector (a.later hs).packet) = V (e.vector a.packet))
    (a : Packet r) : U (e.vector (a.later s hs)) = V (e.vector a) := by
  let L := vectorMap e a.labels
  have he : U.comp (L.comp (laterMap _ hs)) = V.comp L := by
    apply slab_ext
    intro p
    have hp := h ⟨a.size,a.labels,p⟩
    rw [Chain.later_packet] at hp
    exact hp
  exact DFunLike.congr_fun he ⟨a.test,a.support⟩

theorem embedding_range (U : e.Space →ₗᵢ[ℂ] H) (w : Chain r → H)
    (h : ∀ a, U (e.vector a.packet) = w a) :
    LinearMap.range U.toLinearMap = (Submodule.span ℂ (range w)).topologicalClosure := by
  let P := Submodule.span ℂ (range w)
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have hc : IsClosed (U ⁻¹' (P.topologicalClosure : Set H)) :=
      P.isClosed_topologicalClosure.preimage U.continuous
    refine closure_minimal ?_ hc (total e v)
    change Submodule.span ℂ (range (fun a : Chain r => e.vector a.packet)) ≤
      P.topologicalClosure.comap U.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change U (e.vector a.packet) ∈ P.topologicalClosure
    rw [h]
    exact subset_closure (Submodule.subset_span ⟨a,rfl⟩)
  have hc : IsClosed (LinearMap.range U.toLinearMap : Set H) :=
    U.isometry.isClosedEmbedding.isClosed_range
  apply closure_minimal _ hc
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  exact ⟨e.vector a.packet,h a⟩

end TensorOS.CompactOS
