module

public import GNSOperators

@[expose] public section

/-!
# The joint fields and their closed graphs agree on and beyond the packet span
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ClaySpecSmearedField4D Aperanton.LatticeGaugeModel4D
open Aperanton.OSGlobalPoincareGroupLaw4D Aperanton.OSRealTime
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open TensorWightman TensorWightman.QFT TensorOS TensorOS.CompactOS
open TensorWightman.QFT.Scalar.TimeFirst (Test Events square spaceSq transport)
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.ComponentData (Indices reindex Kernels Kinematics)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace AperantonAudit

variable {n m : ℕ} {Tag : Type} {ρ : Tag → ℕ}
  {S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ : FullChannelIdx4D → ℝ} {σ : Index ρ → FullChannelIdx4D}
  (A : MCTensorSO4System S M θ)
  (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)

open TensorOS.Cartesian
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open TensorWightman.QFT.JointVacuum (JointTest cross join_order)
open TensorWightman.QFT.Scalar.TimeFirst (conjTensorProduct pull)
open TensorWightman.QFT.ComponentData (TestPacket mixed WightmanAxioms)
open TensorOS.Separated
namespace AllSectors.GNS
variable {X : Distributions (rank A)} {B : Kernels (rank A)}
  (e : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A))

open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagTimeGap
open Aperanton.L1Translates (trS)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)
open Complex (I)
open TensorWightman.Profile
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst (front matrix ProperMatrix Mat)
open TensorWightman.QFT.JointVacuum (act)
open TensorWightman.QFT.TensorLabels (coefficient)
open Reconstruction (Cyclic)
open OperatorTheory (System)
open ComponentData (concatenate packetStar packetStar_twice packetStar_concatenate
  packetEval mixed_ordered concatenate_assoc vacuum_left vacuum_right)
open JointVacuum (tensor tensorLeft)

variable {Y : System (rank A)} {U : Y.E ≃ₗᵢ[ℂ] H A r}
  (hu : ∀ a, U (Y.packet a) = packetKet A r a)
include hu

theorem domain_eq : Y.borchers.map U.toLinearEquiv.toLinearMap = Domain A r :=
  (borchers A r hu).trans (domain_range A r).symm

theorem domain_iff (x : Y.E) : U x ∈ Domain A r ↔ x ∈ Y.borchers := by
  rw [← domain_eq A r hu]
  refine ⟨?_, fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨v,hv,he⟩
  exact (U.injective he) ▸ hv

def onDomain (hu : ∀ a, U (Y.packet a) = packetKet A r a) : Y.borchers →ₗ[ℂ] Domain A r :=
  (U.toLinearEquiv.toLinearMap.comp Y.borchers.subtype).codRestrict (Domain A r)
    (fun x => (domain_iff A r hu x).mpr x.2)

theorem on_surjective : Surjective (onDomain A r hu) := by
  intro v
  obtain ⟨w,hw⟩ := U.surjective v.val
  have hm : w ∈ Y.borchers := (domain_iff A r hu w).mp (hw.symm ▸ v.2)
  exact ⟨⟨w,hm⟩,Subtype.ext hw⟩

lemma on_generators (p : TestPacket (rank A)) :
    onDomain A r hu (Y.state p) = vector A r p :=
  Subtype.ext ((hu p).trans (vector_eq A r p).symm)

theorem intertwines (p : TestPacket (rank A)) (x : Y.borchers) :
    onDomain A r hu (Y.act p x) = field A r p (onDomain A r hu x) := by
  induction x using Y.state_induction with
  | basis q => rw [Y.act_state,on_generators,on_generators,field_vector]
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul c x hx => simp only [map_smul,hx]

omit hu in
def smeared (p : TestPacket (rank A)) : H A r →ₗ.[ℂ] H A r :=
  ⟨Domain A r,(Domain A r).subtype.comp (field A r p)⟩

theorem adjoint (p : TestPacket (rank A)) :
    (smeared A r p).IsFormalAdjoint (smeared A r (packetStar p)) := by
  intro x y
  obtain ⟨u,rfl⟩ := on_surjective A r hu x
  obtain ⟨v,rfl⟩ := on_surjective A r hu y
  change ⟪(field A r p (onDomain A r hu u) : H A r), (onDomain A r hu v : H A r)⟫_ℂ =
    ⟪(onDomain A r hu u : H A r), (field A r (packetStar p) (onDomain A r hu v) : H A r)⟫_ℂ
  rw [← intertwines,← intertwines]
  exact (U.inner_map_map _ _).trans ((Y.act_pair p u v).trans (U.inner_map_map _ _).symm)

theorem field_closable (p : TestPacket (rank A)) : (smeared A r p).IsClosable :=
  Unbounded.closable (adjoint A r hu p) (ket_total A r)

theorem graphs (p : TestPacket (rank A)) (x y : Y.E) :
    (x,y) ∈ (Y.packetOperator p).closure.graph ↔
      (U x,U y) ∈ (smeared A r p).closure.graph := by
  rw [← Y.action_closure]
  constructor
  · exact Unbounded.map_closed_graph (Y.action_closable p) (field_closable A r hu p)
      U.toLinearIsometry.toContinuousLinearMap (fun u => (LinearPMap.mem_graph_iff _).mpr
        ⟨onDomain A r hu u,rfl,congrArg Subtype.val (intertwines A r hu p u).symm⟩)
  intro h
  have he : ∀ u : (smeared A r p).domain,
      (U.symm u,U.symm (smeared A r p u)) ∈ (Y.action p).graph := by
    intro u
    obtain ⟨v,rfl⟩ := on_surjective A r hu u
    refine (LinearPMap.mem_graph_iff _).mpr ⟨v,(U.symm_apply_apply _).symm,?_⟩
    change (Y.act p v : Y.E) = U.symm (field A r p (onDomain A r hu v))
    rw [← intertwines]
    exact (U.symm_apply_apply _).symm
  have h' := Unbounded.map_closed_graph (field_closable A r hu p) (Y.action_closable p)
    U.symm.toLinearIsometry.toContinuousLinearMap he h
  change (U.symm (U x),U.symm (U y)) ∈ (Y.action p).closure.graph at h'
  rwa [U.symm_apply_apply,U.symm_apply_apply] at h'

end AllSectors.GNS

#print axioms AllSectors.GNS.domain_eq
#print axioms AllSectors.GNS.domain_iff
#print axioms AllSectors.GNS.on_surjective
#print axioms AllSectors.GNS.on_generators
#print axioms AllSectors.GNS.intertwines
#print axioms AllSectors.GNS.adjoint
#print axioms AllSectors.GNS.field_closable
#print axioms AllSectors.GNS.graphs

end AperantonAudit
