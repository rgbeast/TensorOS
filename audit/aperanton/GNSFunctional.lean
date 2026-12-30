module

public import GNSUnitary

@[expose] public section

/-!
# Matrix elements of physical packets on the tube with the first gap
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

open TensorWightman.Tube TensorWightman.Profile
open TensorWightman.QFT.JointVacuum (relative Functional product toPosition)
open TensorWightman.QFT.TensorLabels (component)
open TensorWightman.QFT.Wightman.Multiplet renaming phase → wickPhase
open Fields (basis)
open OperatorTheory (reconstruct)
variable (w : WightmanAxioms B)


def entry (v : w.reconstruct.Space) (i : Fin n → Index (rank A)) : Functional n :=
  (innerSL ℂ v).comp (w.reconstruct.state (component ∘ i))

lemma model_eq (i : Fin n → Index (rank A)) :
    w.reconstruct.state (component ∘ i) =
      (OperatorTheory.reconstruct w).joint (OperatorTheory.reconstruct w).Ω i := by
  apply JointVacuum.product_ext
  intro f
  rw [w.reconstruct.state_product,← OperatorTheory.lift_at]
  refine (OperatorTheory.onCore_ket w.represents _).symm.trans ?_
  exact ((OperatorTheory.reconstruct w).packet_product i f).symm

lemma entry_apply (v : w.reconstruct.Space) (i : Fin n → Index (rank A)) (f : JointTest n) :
    entry A w v i f = ⟪v,(OperatorTheory.reconstruct w).packet ⟨n,i,f⟩⟫_ℂ := by
  rw [entry,model_eq]
  rfl

lemma relative_entry (v : w.reconstruct.Space) (i : Fin n → Index (rank A)) :
    relative (entry A w v i) =
      Cone.scalar (w.reconstruct.fields.system.distribution (component ∘ i)) v := by
  apply ContinuousLinearMap.ext
  intro f
  rw [JointVacuum.relative_apply,entry,JointVacuum.Model.state,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,JointVacuum.momentum_position]
  rfl

theorem supported_entry (v : w.reconstruct.Space) (i : Fin n → Index (rank A)) :
    Forward.Supported univ (entry A w v i) := by
  rw [Forward.Supported,Forward.carrier_all,relative_entry]
  exact w.reconstruct.fields.system.support (TensorExample.translations w.words) _ _

lemma labelled (i : Fin n → Index (rank A)) :
    w.reconstruct.fields.system.distribution (w.fields.label ∘ (basis ∘ i)) =
      factors i • w.reconstruct.fields.system.distribution (component ∘ i) := by
  have he : w.fields.label ∘ (basis ∘ i) = fun k => wickPhase (i k) • component (i k) := by
    funext k
    rw [Function.comp_apply,Function.comp_apply,w.fields.label_basis]
    rfl
  rw [he]
  exact (w.reconstruct.fields.system.multi n).map_smul_univ
    (fun k => wickPhase (i k)) (component ∘ i)

theorem entry_point (v : w.reconstruct.Space) (i : Fin n → Index (rank A))
    {x : Events n} (hx : x ∈ positiveTimes n) :
    factors i * Forward.kernel univ (entry A w v i) (wick x) =
      ⟪v,Physical.vector w ⟨n,i,x,hx⟩⟫_ℂ := by
  have hp := positiveTimes_iff.mp hx
  rw [wick_asFour,(supported_entry A w v i).wick_value hp,JointVacuum.euclidean,
    relative_entry,Physical.vector,ComponentData.WightmanAxioms.osVector,Word.insertions]
  dsimp only
  rw [w.fields.os_pack (TensorExample.translations w.words) _ hp]
  change _ = ⟪v,w.reconstruct.fields.system.distribution (w.fields.label ∘ (basis ∘ i))
    (euclideanTest (Multi.delta n (Forward.asFour n x)))⟫_ℂ
  rw [labelled,_root_.smul_apply,inner_smul_right]
  rfl

end AllSectors.GNS

#print axioms AllSectors.GNS.model_eq
#print axioms AllSectors.GNS.entry_apply
#print axioms AllSectors.GNS.relative_entry
#print axioms AllSectors.GNS.supported_entry
#print axioms AllSectors.GNS.labelled
#print axioms AllSectors.GNS.entry_point

end AperantonAudit
