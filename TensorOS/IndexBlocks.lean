module

public import TensorOS.SectorLimit

@[expose] public section

/-!
# Tensor contractions on a concatenated word factor over its two blocks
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

def splitIndices (i : Fin (n+m) → Index r) :
    Indices i ≃ Indices (i ∘ Fin.castAdd m) × Indices (i ∘ Fin.natAdd n) where
  toFun b := (fun k => b (k.castAdd m),fun k => b (k.natAdd n))
  invFun p := Fin.addCases (motive := fun k => Fin (r (i k).1) → Fin 4) p.1 p.2
  left_inv b := by
    funext k
    cases k using Fin.addCases <;> simp
  right_inv p := by
    apply Prod.ext <;> funext k <;> simp

variable {S : Distributions r} {U : Mat}

theorem product_rotation (e : E1 S) (hu : Rotation U)
    (l : Fin (n+m) → Index r) {f f' : ZeroTest n} {g g' : ZeroTest m}
    (hf : ∀ x, f.val x = f'.val (fun k => U *ᵥ x k))
    (hg : ∀ y, g.val y = g'.val (fun k => U *ᵥ y k)) :
    (∑ b : Indices l, tensorEntry (liftMat U) l b *
      (S (reindex l b ∘ Fin.castAdd m) f' * S (reindex l b ∘ Fin.natAdd n) g')) =
      S (l ∘ Fin.castAdd m) f * S (l ∘ Fin.natAdd n) g := by
  rw [← e.rotation _ _ hu f' f hf,← e.rotation _ _ hu g' g hg,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitIndices l) _ _ (fun b => ?_)
  rw [tensorEntry,Fin.prod_univ_add,mul_mul_mul_comm]
  rfl

lemma appended (i : Fin n → Index r) (j : Fin m → Index r) :
    (Fin.append i j ∘ Fin.castAdd m) = i ∧ (Fin.append i j ∘ Fin.natAdd n) = j :=
  ⟨funext fun _ => Fin.append_left _ _ _,funext fun _ => Fin.append_right _ _ _⟩

end Reverse

end TensorOS
