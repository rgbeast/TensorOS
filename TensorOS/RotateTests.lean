module

public import TensorOS.IndexBlocks

@[expose] public section

/-!
# Rotations act on the full space of flat joint tests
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}
variable {U : Mat}

def rotateEvents (hu : Rotation U) (n : ℕ) : Events n ≃L[ℝ] Events n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x k => U *ᵥ x k
    invFun := fun x k => Uᵀ *ᵥ x k
    left_inv := fun x => funext fun k => by
      simp only [mulVec_mulVec,hu.1,one_mulVec]
    right_inv := fun x => funext fun k => by
      simp only [mulVec_mulVec,mul_eq_one_comm.mp hu.1,one_mulVec]
    map_add' := fun x y => funext fun k => mulVec_add _ _ _
    map_smul' := fun c x => funext fun k => mulVec_smul U c (x k) }

def rotateTest (hu : Rotation U) (f : ZeroTest n) : ZeroTest n :=
  ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotateEvents hu n).symm f.val,by
    rintro k x ⟨i,j,hij,he⟩
    let a := (rotateEvents hu n).symm.toContinuousLinearMap
    have hd : a x ∈ diagonals n := ⟨i,j,hij,congrArg (fun v => Uᵀ *ᵥ v) he⟩
    change iteratedFDeriv ℝ k (f.val ∘ a) x = 0
    rw [a.iteratedFDeriv_comp_right (f.val.smooth _) x le_rfl,f.property k _ hd]
    rfl⟩

lemma rotate_apply (hu : Rotation U) (f : ZeroTest n) (x : Events n) :
    f.val x = (rotateTest hu f).val (fun k => U *ᵥ x k) :=
  congrArg f.val ((rotateEvents hu n).symm_apply_apply x).symm

lemma rotate_offset (hu : Rotation U) (n m : ℕ) (t : Point) :
    (rotateEvents hu (n+m)).symm (offset n m (U *ᵥ t)) = offset n m t := by
  funext k
  change Uᵀ *ᵥ offset n m (U *ᵥ t) k = _
  cases k using Fin.addCases <;> simp [offset,mulVec_mulVec,hu.1]

lemma Compatible.rotate {a : ZeroTest (n+m)} {t : Point} {f : ZeroTest n} {g : ZeroTest m}
    (ha : Compatible f g t a) (hu : Rotation U) :
    Compatible (rotateTest hu f) (rotateTest hu g) (U *ᵥ t) (rotateTest hu a) := by
  intro w
  change a.val ((rotateEvents hu (n+m)).symm (w + _)) = _
  rw [map_add,rotate_offset,ha]
  rfl

end Reverse

end TensorOS
