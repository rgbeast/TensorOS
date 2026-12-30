module

public import GNSTopology

@[expose] public section

/-!
# Left multiplication by native packets on the original GNS quotient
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

/-- This zero records one letter per channel. It assigns no rotation law. -/
abbrev codes : FullChannelIdx4D → ℕ := fun _ => 0
abbrev Native := TestPacket codes

def letter (a : FullChannelIdx4D) : Index codes := ⟨a,Fin.elim0⟩
def block (a : Fin n → FullChannelIdx4D) (f : JointTest n) : Native := ⟨n,letter ∘ a,f⟩

def channels : Kernels codes :=
  fun {n} i => pull (W A r n (Sigma.fst ∘ i))

def ket (p : Native) := original A r ⟨p.size,Sigma.fst ∘ p.labels,p.test⟩

theorem ket_total : Last.Total (ket A r) := by
  apply (original_total A r).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  exact Submodule.subset_span ⟨block p.labels p.test,rfl⟩

theorem ket_gram (p q : Native) :
    ⟪ket A r p,ket A r q⟫_ℂ = mixed (channels A r) p q := by
  rw [ket,ket,original,original,mcGNSState_inner_general]
  dsimp only [mixed,channels]
  rw [Lists.Cut.join_map,join_order]
  change _ = W A r _ _ ((transport _).symm _)
  rw [cross_test]
  rfl

def native : Cyclic (mixed (channels A r)) (H A r) := ⟨ket A r,ket_total A r,ket_gram A r⟩
abbrev Domain := (native A r).domain

theorem domain_range : Domain A r =
    LinearMap.range (mcGNSEmbed (W A r) (AperantonAudit.positive A r)) := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨single (Sigma.fst ∘ p.labels) ((transport _).symm p.test),rfl⟩
  rintro _ ⟨φ,rfl⟩
  have h : φ = ∑ w ∈ φ.support, DFinsupp.single w (φ w) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
  rw [h,map_sum]
  apply Submodule.sum_mem
  intro w _
  have he : ket A r (block w.2 (transport _ (φ w))) =
      mcGNSState (W A r) (AperantonAudit.positive A r) _ w.2 (φ w) := by
    exact congrArg (mcGNSState (W A r) (AperantonAudit.positive A r) _ w.2)
      ((transport w.1).symm_apply_apply (φ w))
  exact Submodule.subset_span ⟨_,he⟩

lemma adjoint_rule (a p q : Native) :
    mixed (channels A r) p (concatenate a q) =
      mixed (channels A r) (concatenate (packetStar a) p) q := by
  rw [mixed_ordered,mixed_ordered,packetStar_concatenate,packetStar_twice]
  exact congrArg (packetEval (channels A r)) (concatenate_assoc (packetStar p) a q).symm

def left (a : Native) : Domain A r →ₗ[ℂ] Domain A r :=
  (native A r).operator (concatenate a) (concatenate (packetStar a)) (adjoint_rule A r a)

theorem inserts (a p : Native) :
    left A r a ((native A r).element p) = (native A r).element (concatenate a p) :=
  (native A r).operator_element _ _ _ _

end AllSectors.GNS

#print axioms AllSectors.GNS.ket_total
#print axioms AllSectors.GNS.ket_gram
#print axioms AllSectors.GNS.domain_range
#print axioms AllSectors.GNS.adjoint_rule
#print axioms AllSectors.GNS.inserts

end AperantonAudit
