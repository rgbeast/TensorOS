module

public import TensorOS.CoreAdjoint

@[expose] public section

/-!
# The reflected adjoint preserves Euclidean covariance and every shell bound
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.CompactOS

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ} {P Q : Data r}

def reversal : Mat := diagonal fun j => if j = 0 then -1 else 1

lemma reversal_sq : reversal * reversal = 1 := by
  rw [reversal,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext j
  simp [apply_ite (fun a : ℝ => a * a)]

lemma reversal_vec (x : Point) : reversal *ᵥ x = reflect x := by
  funext j
  simp [reversal,mulVec_diagonal,reflect,ite_mul]

lemma reflected_rotation {U : Mat} (hu : Rotation U) :
    Rotation (reversal * U * reversal) := by
  have ht : reversalᵀ = reversal := Matrix.diagonal_transpose _
  constructor
  · rw [transpose_mul,transpose_mul,ht]
    calc
      _ = reversal * (Uᵀ * (reversal * reversal) * U) * reversal := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [reversal_sq,mul_one,hu.1,mul_one,reversal_sq]
  rw [det_mul,det_mul,hu.2,mul_one,← det_mul,reversal_sq,det_one]

lemma reflected_entry (U : Mat) (i : Fin n → Index r) (b : Indices i) :
    tensorEntry (liftMat (reversal * U * reversal)) i b =
      parity (reindex i b) * tensorEntry (liftMat U) i b * parity i := by
  have h (k l : Fin 4) : liftMat (reversal * U * reversal) k l =
      signIndex k * liftMat U k l * signIndex l := by
    simp only [liftMat_apply,reversal,mul_diagonal,diagonal_mul,Complex.ofReal_mul,
      signIndex,apply_ite Complex.ofReal,Complex.ofReal_neg,Complex.ofReal_one]
  simp only [tensorEntry,h,Finset.prod_mul_distrib,ComponentData.reindex,parity]
  rfl

theorem Symmetries.dual_data (h : Symmetries P) : Symmetries (dual P) := by
  constructor
  · intro n i v f g he
    rw [dual_apply,dual_apply,h.translation i (reflect v) (mirror n f) (mirror n g)]
    intro x
    rw [mirror_apply,mirror_apply,he]
    apply congrArg (conj ∘ f.val)
    funext k
    simp [theta,map_add]
  · intro n i U hu f g he
    have ht := h.rotation i _ (reflected_rotation hu) (mirror n f) (mirror n g) (by
      intro x
      rw [mirror_apply,mirror_apply,he]
      apply congrArg (conj ∘ f.val)
      funext k
      simp [theta,← mulVec_mulVec,reversal_vec])
    rw [dual_apply,← ht,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc : conj (tensorEntry (liftMat U) i b) = tensorEntry (liftMat U) i b := by
      simp [tensorEntry]
    rw [dual_apply,reflected_entry,map_mul,map_mul,map_mul,hc,parity_conj,parity_conj]
    calc
      _ = parity i * parity i * (tensorEntry (liftMat U) i b *
          (parity (reindex i b) * conj (P (reindex i b) (mirror n f)))) := by
        rw [parity_sq,one_mul]
      _ = _ := by ring
  intro n i σ f g he
  rw [dual_apply,dual_apply,parity_permute,h.symmetry i σ (mirror n f) (mirror n g)]
  intro x
  rw [mirror_apply,mirror_apply,he]
  rfl

theorem UnitValue.dual_data (h : UnitValue P) : UnitValue (dual P) := by
  intro i f
  rw [dual_apply,h,mirror_apply,starRingEnd_self_apply,
    show theta (0 : Events 0) = 0 from Subsingleton.elim _ _]
  simp [parity]

theorem Growth.dual_data (h : Growth P) : Growth (dual P) := by
  intro T ht
  obtain ⟨D,q,b,hD,hg⟩ := h T ht
  refine ⟨D,q,b,hD,?_⟩
  intro n hn i hi δ R hd hu hr f hs
  rw [dual_apply,norm_mul,parity_norm,one_mul,Complex.norm_conj,← mirror_integral f]
  exact hg hn i hi hd hu hr _ (mirror_shell hs)

end TensorOS.CompactOS
