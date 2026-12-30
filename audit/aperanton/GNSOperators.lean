module

public import GNSAppend

@[expose] public section

/-!
# The Cartesian insertion is an explicit finite sum of native operators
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

def field (p : TestPacket (rank A)) : Domain A r →ₗ[ℂ] Domain A r :=
  ∑ u : (family A).Terms p.labels, mixingWeight A p.labels u •
    left A r (block (letters A p.labels u) p.test)

theorem field_acts (p : TestPacket (rank A)) (x : Domain A r) :
    field A r p x = ∑ u : (family A).Terms p.labels, mixingWeight A p.labels u •
      left A r (block (letters A p.labels u) p.test) x := by
  rw [field,LinearMap.sum_apply]
  rfl

theorem block_cat (i : Fin n → FullChannelIdx4D) (j : Fin m → FullChannelIdx4D)
    (f : JointTest n) (g : JointTest m) :
    block (Fin.append i j) (tensor f g) = concatenate (block i f) (block j g) := by
  unfold block concatenate
  rw [after_append]

theorem field_product (p q : TestPacket (rank A)) :
    field A r (concatenate p q) = (field A r p).comp (field A r q) := by
  obtain ⟨σ,hσ⟩ := split A p.labels q.labels
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,field_acts,field_acts,field_acts]
  simp only [concatenate,map_sum,map_smul,Finset.smul_sum,smul_smul]
  erw [← Equiv.sum_comp σ,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨h,c⟩ := factorization A p.labels q.labels (hσ u v)
  rw [h,c,block_cat,multiply,LinearMap.comp_apply]

def vector (p : TestPacket (rank A)) := field A r p (groundState A r)

theorem vector_eq (p : TestPacket (rank A)) :
    (vector A r p : H A r) = packetKet A r p := by
  simp only [vector,field_acts,generates,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Reconstruction.Cyclic.value,packetKet,componentKet,packed,Cartesian.Family.combine,
    nativeKet,Finset.smul_sum,smul_smul,mixingWeight]
  rfl

theorem field_vector (p q : TestPacket (rank A)) :
    field A r p (vector A r q) = vector A r (concatenate p q) := by
  rw [vector,vector,field_product]
  rfl

end AllSectors.GNS

#print axioms AllSectors.GNS.field_acts
#print axioms AllSectors.GNS.block_cat
#print axioms AllSectors.GNS.field_product
#print axioms AllSectors.GNS.vector_eq
#print axioms AllSectors.GNS.field_vector

end AperantonAudit
