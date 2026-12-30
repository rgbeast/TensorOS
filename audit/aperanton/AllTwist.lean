module

public import AllProjection

@[expose] public section

/-!
# Projection preserves the mixed expansion and proper rotation law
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

lemma twist (R : Rot) (f : OffDiagSchwartzSubmodule n) :
    turn n (offDiagO4N n ⟨R.1,R.2.1⟩ f) =
      offDiagO4N n (inc (Cartesian.mirror R)) (turn n f) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  rw [turn_apply]
  change f.val (fun k => R.val *ᵥ TensorOS.reflect (x k)) =
    (turn n f).val (fun k => (Cartesian.mirror R).val *ᵥ x k)
  rw [turn_apply]
  apply congrArg f.val
  funext k
  change _ = TensorOS.reflect ((CompactOS.reversal * R.val * CompactOS.reversal) *ᵥ x k)
  rw [← reversal_vec,← reversal_vec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,reversal_sq,one_mul]

lemma slot_sign (a : Fin n → FullChannelIdx4D) (k : Fin n) (u : (family A).Label)
    (hu : u ∈ (A.toBasis (a k)).support) :
    parity θ (Function.update a k (A.basisChan u)) = parity θ a := by
  apply congrArg Complex.ofReal
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = k
  · subst j
    rw [Function.update_self,A.hToBasis_theta _ u hu]
  rw [Function.update_of_ne h]

theorem decomposition_project (a : Fin n → FullChannelIdx4D) (k : Fin n)
    (f : OffDiagSchwartzSubmodule n) :
    project M θ n a f =
      ∑ u ∈ (A.toBasis (a k)).support, (A.toBasis (a k) u : ℂ) *
        project M θ n (Function.update a k (A.basisChan u)) f := by
  rw [project_apply,A.hToBasis_schwinger n a k,A.hToBasis_schwinger n a k,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [project_apply,slot_sign A a k u hu]
  ring

theorem rotation (a : Fin n → (family A).Label) (R : Rot) (f : OffDiagSchwartzSubmodule n) :
    project M θ n (A.basisChan ∘ a) (offDiagO4N n ⟨R.1,R.2.1⟩ f) =
      ∑ j : ∀ k, Fin (A.secDim (a k).1),
        ((∏ k, A.D_so4 (a k).1 R (j k) (a k).2 : ℝ) : ℂ) *
          project M θ n (fun k => A.basisChan ⟨(a k).1,j k⟩) f := by
  let U := Cartesian.mirror R
  have h := A.hSchwinger_so4_basis n a R f
  have g := A.hSchwinger_so4_basis n a U (turn n f)
  rw [project_apply,twist]
  change (M n (fun k => A.basisChan (a k)) _ + _ *
    M n (fun k => A.basisChan (a k)) (offDiagO4N n ⟨U.1,U.2.1⟩ (turn n f))) / 2 = _
  rw [h,g,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  let b := fun k => A.basisChan ⟨(a k).1,j k⟩
  have hs : parity θ (A.basisChan ∘ a) * ((∏ k, A.D_so4 (a k).1 U (j k) (a k).2 : ℝ) : ℂ) =
      parity θ b * ((∏ k, A.D_so4 (a k).1 R (j k) (a k).2 : ℝ) : ℂ) := by
    unfold parity
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact congrArg Complex.ofReal (Finset.prod_congr rfl fun k _ =>
      parity_action A (a k).1 R (j k) (a k).2)
  rw [← mul_assoc,hs,project_apply]
  unfold b
  ring

end AllSectors

#print axioms AllSectors.twist
#print axioms AllSectors.decomposition_project
#print axioms AllSectors.rotation

end AperantonAudit
