module

public import GNSFields

@[expose] public section

/-!
# Factorization of the tensor change of coordinates under concatenation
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

lemma after_append {P Q : Type} (c : P → Q) (i : Fin n → P) (j : Fin m → P) :
    c ∘ Fin.append i j = Fin.append (c ∘ i) (c ∘ j) := by
  funext k
  cases k using Fin.addCases <;> simp

lemma product_append {P : Type} (c : P → ℂ) (i : Fin n → P) (j : Fin m → P) :
    (∏ k, c (Fin.append i j k)) = (∏ k, c (i k)) * ∏ k, c (j k) := by
  rw [Fin.prod_univ_add]
  simp

variable (i : Fin n → Index (rank A)) (j : Fin m → Index (rank A))

theorem split :
    ∃ e : (family A).Terms i × (family A).Terms j ≃ (family A).Terms (Fin.append i j),
      ∀ u v, pack (family A).slot (Fin.append i j) (e (u,v)) =
        Fin.append (pack (family A).slot i u) (pack (family A).slot j v) := by
  let T := (family A).slot
  have hx (p : Choices T i × Choices T j) : ∃ w,
      pack T (Fin.append i j) w = Fin.append (pack T i p.1) (pack T j p.2) := by
    apply pack_intro
    rw [after_append]
    rfl
  choose L hL using hx
  have hi : Injective L := by
    rintro ⟨s,t⟩ ⟨u,v⟩ h
    have he := (hL (s,t)).symm.trans ((congrArg (pack T _) h).trans (hL (u,v)))
    refine Prod.ext (pack_inj T i ?_) (pack_inj T j ?_)
    · exact funext fun k => by simpa using congrFun he (Fin.castAdd m k)
    exact funext fun k => by simpa using congrFun he (Fin.natAdd n k)
  have hs : Bijective L := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hi,?_⟩
    simp only [Choices,Fintype.card_prod,Fintype.card_pi,Fin.prod_univ_add,Fin.append_left,
      Fin.append_right]
  exact ⟨Equiv.ofBijective L hs,fun u v => hL (u,v)⟩

def mixingWeight (u : (family A).Terms i) :=
  (factors i)⁻¹ * ((family A).coeff i u * (weight θ (letters A i u))⁻¹)

theorem factorization {u : (family A).Terms i} {v : (family A).Terms j}
    {w : (family A).Terms (Fin.append i j)}
    (h : pack (family A).slot (Fin.append i j) w =
      Fin.append (pack (family A).slot i u) (pack (family A).slot j v)) :
    letters A (Fin.append i j) w = Fin.append (letters A i u) (letters A j v) ∧
    mixingWeight A (Fin.append i j) w = mixingWeight A i u * mixingWeight A j v := by
  let L := fun p : Σ s, (family A).slot s => A.basisChan ((family A).basis p.1 p.2)
  let W := fun p : Σ s, (family A).slot s => (family A).entry p.1 p.2
  have he : letters A (Fin.append i j) w = Fin.append (letters A i u) (letters A j v) :=
    (congrArg (L ∘ ·) h).trans (after_append L _ _)
  refine ⟨he,?_⟩
  have hc : (family A).coeff (Fin.append i j) w = (family A).coeff i u * (family A).coeff j v :=
    by
      change (∏ k, W (pack (family A).slot (Fin.append i j) w k)) =
        (∏ k, W (pack (family A).slot i u k)) * ∏ k, W (pack (family A).slot j v k)
      rw [h,product_append]
  have hf : factors (Fin.append i j) = factors i * factors j :=
    product_append Wightman.Multiplet.phase i j
  have hw : weight θ (Fin.append (letters A i u) (letters A j v)) =
      weight θ (letters A i u) * weight θ (letters A j v) :=
    product_append (phase θ) (letters A i u) (letters A j v)
  unfold mixingWeight
  rw [he,hc,hf,hw,mul_inv_rev,mul_inv_rev]
  ring

end AllSectors.GNS

#print axioms AllSectors.GNS.after_append
#print axioms AllSectors.GNS.product_append
#print axioms AllSectors.GNS.split
#print axioms AllSectors.GNS.factorization

end AperantonAudit
