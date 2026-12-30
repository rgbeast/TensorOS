module

public import GNSIntertwine

@[expose] public section

/-!
# Every native insertion has a finite Cartesian expansion on the full domain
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

lemma update_first (a : Fin n → FullChannelIdx4D) (b : Fin m → FullChannelIdx4D)
    (k : Fin n) (c : FullChannelIdx4D) :
    update (Fin.append a b) (Fin.castAdd m k) c = Fin.append (update a k c) b := by
  funext l
  cases l using Fin.addCases with
  | left i =>
    by_cases e : i = k
    · subst i
      rw [Fin.append_left,update_self,update_self]
    rw [update_of_ne (show Fin.castAdd m i ≠ Fin.castAdd m k from
      fun eq => e (Fin.ext (congrArg (fun j : Fin (n+m) => j.val) eq))),Fin.append_left,Fin.append_left,update_of_ne e]
  | right i =>
    have h : Fin.natAdd n i ≠ Fin.castAdd m k := fun e =>
      (show n+i.val ≠ k.val by omega) (congrArg Fin.val e)
    rw [update_of_ne h,Fin.append_right,Fin.append_right]

def unphase (f : JointTest n) (a : Fin n → FullChannelIdx4D) :=
  (weight θ a)⁻¹ • left A r (block a f)

lemma on_right (f : JointTest n) (a : Fin n → FullChannelIdx4D) (p : Native) :
    (unphase A r f a ((native A r).element p) : H A r) =
      weight θ (Sigma.fst ∘ p.labels) • nativeKet A r
        (Fin.append a (Sigma.fst ∘ p.labels)) (tensor f p.test) := by
  have hw : weight θ (Fin.append a (Sigma.fst ∘ p.labels)) =
      weight θ a * weight θ (Sigma.fst ∘ p.labels) :=
    product_append (phase θ) a (Sigma.fst ∘ p.labels)
  rw [unphase,LinearMap.smul_apply,inserts,Submodule.coe_smul_of_tower,
    Reconstruction.Cyclic.value,nativeKet,hw,mul_inv_rev,smul_smul,← mul_assoc,
    mul_inv_cancel₀ (weight_ne _ _),one_mul]
  change _ • mcGNSState (W A r) (AperantonAudit.positive A r) (n+p.size)
    (Sigma.fst ∘ Fin.append (letter ∘ a) p.labels) ((transport _).symm (tensor f p.test)) = _
  rw [after_append]
  rfl

theorem left_slots (f : JointTest n) : Expands A (unphase A r f) := by
  intro a k
  apply (native A r).on_elements
  intro p
  apply Subtype.ext
  let b := Sigma.fst ∘ p.labels
  have hx := vector_slots A r (tensor f p.test) (Fin.append a b) (Fin.castAdd p.size k)
  rw [Fin.append_left] at hx
  simp only [update_first] at hx
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,on_right]
  rw [hx,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem decode_left (a : Fin n → FullChannelIdx4D) (f : JointTest n) :
    left A r (block a f) = ∑ t : Terms A a, phaseCoeff A t • field A r ⟨n,source A t,f⟩ := by
  have h := congrArg (fun L => weight θ a • L) (expansion A _ (left_slots A r f) a)
  simp only [Cartesian.Family.combine,unphase,smul_inv_smul₀ (weight_ne θ a),
    Finset.smul_sum,smul_smul] at h
  rw [h]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [field,Finset.smul_sum,phaseCoeff,mixingWeight,smul_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_assoc _ (factors _) _,mul_inv_cancel_left₀ (factors_ne _),mul_assoc]
  rfl

end AllSectors.GNS

#print axioms AllSectors.GNS.update_first
#print axioms AllSectors.GNS.on_right
#print axioms AllSectors.GNS.left_slots
#print axioms AllSectors.GNS.decode_left

end AperantonAudit
