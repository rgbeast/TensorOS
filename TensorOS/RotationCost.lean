module

public import TensorOS.CutDecay

@[expose] public section

/-!
# The cost of summing tensor components after a proper rotation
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
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {T : Set Tag} {p : ℕ}

def components (r : Tag → ℕ) (T : Set Tag) : Set (Index r) := {i | i.1 ∈ T}

lemma components.reindexed {i : Fin n → Index r} (hi : ∀ j, i j ∈ components r T)
    (b : Indices i) : ∀ j, reindex i b j ∈ components r T := hi

lemma Rotation.tensor_cost (hU : Rotation U) (i : Fin n → Index r) (b : Indices i) :
    ‖tensorEntry (liftMat U) i b‖ ≤ 1 := by
  simp only [tensorEntry,norm_prod,liftMat_apply,Complex.norm_real,Real.norm_eq_abs]
  apply Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
  exact fun _ _ => Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hU.entry _ _)

lemma components.count {i : Fin n → Index r} (hi : ∀ j, i j ∈ components r T)
    (hp : ∀ t ∈ T, r t ≤ p) : (Fintype.card (Indices i) : ℝ) ≤ (4^p)^n := by
  suffices Fintype.card (Indices i) ≤ ((4:ℕ)^p)^n by exact_mod_cast this
  unfold Indices
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : Fin n, (4:ℕ)^p := by
      apply Finset.prod_le_prod
      intro j _
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (hp _ (hi j))
    _ = _ := by simp

lemma E1.transfer (e : E1 S) (i : Fin n → Index r) (hi : ∀ j, i j ∈ components r T)
    (hp : ∀ t ∈ T, r t ≤ p) (hU : Rotation U) (v : Point) (f : ZeroTest n)
    (hc : HasCompactSupport ⇑f.val) (hs : ∀ x ∈ tsupport ⇑f.val, Injective x)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
       ‖S i (push hU v f hc hs)‖ * B ≤ C) :
    ‖S i f‖ * B ≤ (4^p)^n * C := by
  rw [← e.affine i hU v f hc hs]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hB).trans
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ : Indices i, C := by
      apply Finset.sum_le_sum; intro b _
      rw [norm_mul,mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (hU.tensor_cost i b)).trans
        (hb _ (components.reindexed hi b))
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (components.count hi hp) hC

end TensorOS
