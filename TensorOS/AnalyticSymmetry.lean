module

public import TensorOS.RotatedDomain
public import TensorOS.TraceMotions

@[expose] public section

/-!
# Complex Euclidean rotations and exchanges on the entire atlas

Permutation identities hold without restricting either permuted
configuration to an ordered chamber. The rotation matrix acts on
polarizations by the complex Lorentz transformation D U D⁻¹.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS
open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F H : AnalyticData.Family r} {B : ComponentData.Kernels r}
variable {x : Events n} {z : ComplexPoints n}

lemma complex_entry (U : Mat) (i : Fin n → Index r) (b : Indices i) :
    factors i * tensorEntry (complexMatrix U) i b =
      tensorEntry (liftMat U) i b * factors (reindex i b) := by
  unfold factors tensorEntry
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold Wightman.Multiplet.phase ComponentData.reindex
  dsimp only
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [complexMatrix,Matrix.of_apply,liftMat_apply,mul_comm _ (_ * _⁻¹),
    inv_mul_cancel_right₀ (multiplier_ne _),mul_comm]

namespace WickPair

theorem symmetric (h : WickPair S F) (e : E3 S) (σ : Equiv.Perm (Fin n))
    (i : Fin n → Index r) (hz : z ∈ rotated n) : F (i ∘ σ) (rearrangeC σ z) = F i z := by
  have hd := (h.analytic (i ∘ σ)).differentiableOn.comp (rearrangeC σ).differentiable.differentiableOn
    (fun _ hw => permute_mem σ hw)
  apply rotated_unique hd (h.analytic i).differentiableOn _ hz
  intro x hx
  have he := h.density.permuted e σ i hx
  simp only [euclideanTrace,factors_perm] at he
  rw [Function.comp_apply,rearrangeC_wick]
  exact mul_left_cancel₀ (factors_ne i) he

theorem rotation (h : WickPair S F) (e : E1 S) {U : Mat} (hu : Rotation U)
    (i : Fin n → Index r) (hz : z ∈ rotated n) :
    (∑ b : Indices i, tensorEntry (complexMatrix U) i b *
      F (reindex i b) (rotateC U n z)) = F i z := by
  have hd : DifferentiableOn ℂ (fun w => ∑ b : Indices i, tensorEntry (complexMatrix U) i b *
      F (reindex i b) (rotateC U n w)) (rotated n) :=
    DifferentiableOn.fun_sum fun b _ =>
      ((h.analytic _).differentiableOn.comp (rotateC U n).differentiable.differentiableOn
        (fun _ hw => rotate_mem hu hw)).const_mul _
  apply rotated_unique hd (h.analytic i).differentiableOn _ hz
  intro x hx
  apply mul_left_cancel₀ (factors_ne i)
  simpa only [Finset.mul_sum,← mul_assoc,complex_entry,rotateC_wick,euclideanTrace]
    using h.density.affine e hu 0 i hx

end WickPair

end TensorOS
