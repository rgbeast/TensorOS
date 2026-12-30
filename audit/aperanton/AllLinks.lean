module

public import AllIntrinsic

@[expose] public section

/-!
# Every lifted Wightman component is a finite combination of native ones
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

open Aperanton.LorentzForwardTube4D Matrix
open Aperanton.ContinuumO4Restoration4D
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
open TensorOS.Cartesian
namespace AllSectors

open Aperanton.OffDiagTubePolyBoundAndLocality4D
open TensorOS.Separated
open TensorWightman.QFT.JointVacuum (Functional relative)
variable {X : Distributions (rank A)} {B : Kernels (rank A)}
  (e : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A))

open TensorWightman.QFT.Scalar.TimeFirst (pull pull_apply)

lemma weight_ne (θ : FullChannelIdx4D → ℝ) (a : Fin n → FullChannelIdx4D) :
    weight θ a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
  (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ) _).2

def normalized (a : Fin n → FullChannelIdx4D) : Functional n :=
  (weight θ a)⁻¹ • pull (W A r n a)

include e

theorem tensor_link (b : FullBoundary X B) (h : Basic X) (i : Fin n → Index (rank A)) :
    Link (arrays A i) (factors i • B i) := by
  have hi : CompactOS.restrict X i = arrays A i :=
    congrArg (fun D : CompactOS.Data (rank A) => D i) e
  rw [← hi]
  exact Link.of_boundary b h i

theorem unscaled (b : FullBoundary X B) (h : Basic X) (a : Fin n → FullChannelIdx4D) :
    Link (coreForms M n a) ((weight θ a)⁻¹ • decoded A B a) := by
  rw [core A a]
  have he : (weight θ a)⁻¹ • decoded A B a =
      ∑ t : Terms A a, coeff A t • (factors (source A t) • B (source A t)) := by
    rw [decoded,Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul,smul_smul,phaseCoeff,mul_assoc (weight θ a),inv_mul_cancel_left₀ (weight_ne θ a)]
  rw [he]
  exact Link.mix (fun t => tensor_link A e b h (source A t)) (fun t => coeff A t)

theorem pull_eq (b : FullBoundary X B) (k : Kinematics B) (a : Fin n → FullChannelIdx4D) :
    pull (W A r n a) = decoded A B a := by
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨g,rfl⟩ := (transport n).surjective f
  exact (pull_apply (W A r n a) g).trans (identity A r e b k a g)

theorem link (b : FullBoundary X B) (k : Kinematics B) (h : Basic X)
    (a : Fin n → FullChannelIdx4D) : Link (coreForms M n a) (normalized A r a) := by
  rw [normalized,pull_eq A r e b k]
  exact unscaled A e b h a

theorem reverse (b : FullBoundary X B) (k : Kinematics B) (h : Basic X)
    (i : Fin n → Index (rank A)) :
    factors i • B i = (family A).combine (fun a => normalized A r (A.basisChan ∘ a)) i := by
  have H := Link.mix (fun t : (family A).Terms i =>
    link A r e b k h (A.basisChan ∘ (family A).word i t)) ((family A).coeff i)
  exact ((tensor_link A e b h i).eq_iff H).mp rfl

omit e in
theorem native_relations {J : Type} [Fintype J] (a : J → Fin n → FullChannelIdx4D)
    (c : J → ℂ) (r : Lift.Covariance M θ) :
    (∑ j, c j • coreForms M n (a j)) = 0 ↔ (∑ j, c j • normalized A r (a j)) = 0 := by
  obtain ⟨_,⟨t,h,_,_,⟨b,k,_⟩,_⟩,_⟩ := CompactOS.reconstruct (strong A r)
  exact Link.relations (fun j => link A r t b k h (a j)) c

theorem equality (b : FullBoundary X B) (k : Kinematics B) (h : Basic X)
    (n : ℕ) :
    Submodule.span ℂ (range (fun i : Fin n → Index (rank A) => B i)) =
    Submodule.span ℂ (range (fun a : Fin n → FullChannelIdx4D => pull (W A r _ a))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    dsimp only
    have hi := reverse A r e b k h i
    rw [← inv_smul_smul₀ (factors_ne i) (B i),hi]
    apply Submodule.smul_mem
    unfold Cartesian.Family.combine
    apply Submodule.sum_mem
    intro u _
    apply Submodule.smul_mem
    unfold normalized
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  dsimp only
  rw [pull_eq A r e b k]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_,rfl⟩)

end AllSectors

#print axioms AllSectors.weight_ne
#print axioms AllSectors.tensor_link
#print axioms AllSectors.unscaled
#print axioms AllSectors.pull_eq
#print axioms AllSectors.link
#print axioms AllSectors.reverse
#print axioms AllSectors.native_relations

#print axioms AllSectors.equality

end AperantonAudit
