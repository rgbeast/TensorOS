module

public import GNSInsertion

@[expose] public section

/-!
# A native operator-valued tempered distribution on the common Borchers domain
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

theorem identity : left A r (ComponentData.vacuum codes) = LinearMap.id := by
  apply (native A r).on_elements
  intro p
  rw [inserts,vacuum_left]
  rfl

theorem multiply (a b : Native) :
    left A r (concatenate a b) = (left A r a).comp (left A r b) := by
  apply (native A r).on_elements
  intro p
  rw [LinearMap.comp_apply,inserts,inserts,inserts,concatenate_assoc]

def groundState := (native A r).element (ComponentData.vacuum codes)

theorem generates (a : Native) :
    left A r a (groundState A r) = (native A r).element a := by
  rw [groundState,inserts,vacuum_right]

theorem native_vac : (groundState A r : H A r) = AperantonAudit.vacuum A r := by
  change mcGNSState (W A r) (AperantonAudit.positive A r) 0 _ _ = _
  dsimp only [ComponentData.vacuum]
  erw [mcGNSState_zero,Scalar.TimeFirst.transport_symm_apply,JointVacuum.empty_product,one_smul]

theorem formal (a : Native) (x y : Domain A r) :
    ⟪(left A r a x : H A r),(y : H A r)⟫_ℂ =
      ⟪(x : H A r),(left A r (packetStar a) y : H A r)⟫_ℂ := by
  refine (native A r).induction (fun v => ⟪(left A r a v : H A r),(y : H A r)⟫_ℂ =
    ⟪(v : H A r),(left A r (packetStar a) y : H A r)⟫_ℂ) ?_ ?_ ?_ ?_ x
  · intro p
    rw [inserts,Reconstruction.Cyclic.value,Reconstruction.Cyclic.value,left,
      Reconstruction.Cyclic.operator_read,packetStar_twice]
  · simp
  · intro v w hv hw
    simp only [map_add,Submodule.coe_add,inner_add_left,hv,hw]
  · intro c v hv
    simp only [map_smul,Submodule.coe_smul_of_tower,inner_smul_left,hv]

def operator (a : Native) : H A r →ₗ.[ℂ] H A r :=
  ⟨Domain A r,(Domain A r).subtype.comp (left A r a)⟩

theorem closable (a : Native) : (operator A r a).IsClosable :=
  Unbounded.closable (S := operator A r (packetStar a)) (formal A r a) (ket_total A r)

theorem tempered (a : Fin n → FullChannelIdx4D) (x : Domain A r) :
    ∃! T : JointTest n →L[ℂ] H A r,
      ∀ f, T f = (left A r (block a f) x : H A r) := by
  suffices h : ∃ T : JointTest n →L[ℂ] H A r,
      ∀ f, T f = (left A r (block a f) x : H A r) from
    h.elim fun T hT => ⟨T,hT,fun _ hu => ContinuousLinearMap.ext fun f =>
      (hu f).trans (hT f).symm⟩
  refine (native A r).induction (fun v => ∃ T : JointTest n →L[ℂ] H A r,
    ∀ f, T f = (left A r (block a f) v : H A r)) ?_ ?_ ?_ ?_ x
  · intro p
    let j := Fin.append (letter ∘ a) p.labels
    refine ⟨(mcGNSState (W A r) (AperantonAudit.positive A r) _ (Sigma.fst ∘ j)).comp
      ((transport (n+p.size)).symm.toContinuousLinearMap.comp (tensorLeft p.size p.test n)),?_⟩
    intro f
    rw [inserts]
    rfl
  · exact ⟨0,fun _ => by simp⟩
  · rintro u v ⟨T,hT⟩ ⟨U,hU⟩
    exact ⟨T+U, fun _ => by rw [add_apply,hT,hU,map_add,Submodule.coe_add]⟩
  · rintro c u ⟨T,hT⟩
    exact ⟨c • T, fun _ => by rw [smul_apply,hT,map_smul,Submodule.coe_smul_of_tower]⟩

end AllSectors.GNS

#print axioms AllSectors.GNS.identity
#print axioms AllSectors.GNS.multiply
#print axioms AllSectors.GNS.generates
#print axioms AllSectors.GNS.native_vac
#print axioms AllSectors.GNS.formal
#print axioms AllSectors.GNS.closable
#print axioms AllSectors.GNS.tempered

end AperantonAudit
