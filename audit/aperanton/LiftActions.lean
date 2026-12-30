module

public import LiftBasis

@[expose] public section

/-!
# Tensor powers in the native sector coordinates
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
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
namespace Lift

def power {𝕜 : Type} [CommSemiring 𝕜] (s : Named) :
    Matrix (Fin 4) (Fin 4) 𝕜 →* Matrix (Slot s) (Slot s) 𝕜 where
  toFun B := fun i j => ∏ k, B (dec s i k) (dec s j k)
  map_one' := by
    ext i j
    change (∏ k, (1 : Matrix (Fin 4) (Fin 4) 𝕜) (dec s i k) (dec s j k)) = _
    by_cases h : i = j
    · subst j
      simp
    rw [Matrix.one_apply_ne h]
    have hi : dec s i ≠ dec s j := (dec s).injective.ne h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
  map_mul' B C := by
    ext i j
    change (∏ k, (B*C) (dec s i k) (dec s j k)) =
      ∑ l, (∏ k, B (dec s i k) (dec s l k)) * (∏ k, C (dec s l k) (dec s j k))
    rw [← Equiv.sum_comp (dec s).symm]
    simp only [Matrix.mul_apply,Fintype.prod_sum,Equiv.apply_symm_apply,
      ← Finset.prod_mul_distrib]

def D (s : Named) (R : Rot) : Slot s → Slot s → ℝ := power s R.1

def W (s : Named) : ComplexSO4 →* Matrix (Slot s) (Slot s) ℂ :=
  (power s).comp wickConjMat

lemma D_one (s : Named) (i j : Slot s) : D s 1 i j = if i = j then 1 else 0 := by
  change power s (1 : Mat) i j = _
  rw [map_one, Matrix.one_apply]

lemma D_mul (s : Named) (R U : Rot) (i j : Slot s) :
    D s (R*U) i j = ∑ k, D s R i k * D s U k j := by
  change power s (R.val * U.val) i j = _
  rw [map_mul]
  rfl

lemma D_cont (s : Named) (i j : Slot s) : Continuous (fun R : Rot => D s R i j) := by
  change Continuous fun R : Rot => ∏ k, R.val (dec s i k) (dec s j k)
  exact continuous_finsetProd _ fun k _ => continuous_subtype_val.matrix_elem _ _

lemma D_empty (s : Named) (hs : order s = 0) (R : Rot) (i j : Slot s) : D s R i j = 1 := by
  have : IsEmpty (Fin (order s)) := by rw [hs]; infer_instance
  change (∏ k, R.val (dec s i k) (dec s j k)) = 1
  simp

lemma W_empty (s : Named) (hs : order s = 0) (g : ComplexSO4) (i j : Slot s) :
    W s g i j = 1 := by
  have : IsEmpty (Fin (order s)) := by rw [hs]; infer_instance
  change (∏ k, wickConjMat g (dec s i k) (dec s j k)) = 1
  simp

lemma W_stress (g : ComplexSO4) (p q : Fin 4 × Fin 4) :
    W stress g (e2 p) (e2 q) = mcWickConjMat2 g p q := by
  change (∏ k : Fin 2, wickConjMat g ((enc stress).symm (enc stress _) k)
    ((enc stress).symm (enc stress _) k)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Fin.prod_univ_two]
  rfl

lemma W_curv (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    W curvature g (e4 p) (e4 q) = mcWickConjMat4 g p q := by
  change (∏ k : Fin 4, wickConjMat g ((enc curvature).symm (enc curvature _) k)
    ((enc curvature).symm (enc curvature _) k)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Fin.prod_univ_four]
  rfl

lemma plane (i j : Fin 4) :
    Differentiable ℂ (fun z : ℂ => complexSO4Rot01Mat (Complex.I * z) i j) := by
  fin_cases i <;> fin_cases j <;> simp [complexSO4Rot01Mat] <;> fun_prop

lemma twisted (i j : Fin 4) :
    Differentiable ℂ (fun z : ℂ => wickConjMat (complexSO4Rot01 (Complex.I*z)) i j) := by
  change Differentiable ℂ (fun z : ℂ =>
    (wickDiag * complexSO4Rot01Mat (Complex.I*z) * unwickDiag) i j)
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun l _ => (Differentiable.fun_sum fun h _ =>
    differentiable_const _ |>.mul (plane h l)).mul (differentiable_const _)

lemma W_holo (s : Named) (i j : Slot s) :
    Differentiable ℂ (fun z : ℂ => W s (complexSO4Rot01 (Complex.I*z)) j i) := by
  change Differentiable ℂ (fun z : ℂ => ∏ k, wickConjMat (complexSO4Rot01 (Complex.I*z))
    (dec s j k) (dec s i k))
  exact Differentiable.fun_finsetProd fun _ _ => twisted _ _

end Lift

#print axioms Lift.D_mul
#print axioms Lift.D_cont
#print axioms Lift.W_stress
#print axioms Lift.W_curv

#print axioms Lift.W_holo

end AperantonAudit
