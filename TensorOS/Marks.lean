module

public import TensorOS.JointTimes

@[expose] public section

/-!
# Ordered field slots with an arbitrary finite set of active gaps

An active position is the number of fields strictly to its left.
Cutting at the median active position balances the marks, including
when large unmarked subwords occur between two marks.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Gaps

variable {ι : Type} {n l r : ℕ}

structure Marks (ι : Type) (n : ℕ) where
  pos : ι → ℕ
  lower : ∀ i, 0 < pos i
  upper : ∀ i, pos i < n
  inj : Injective pos

def Partition (p : Marks ι n) (e : Option (Fin l ⊕ Fin r) ≃ ι) : Prop :=
  (∀ i, p.pos (e (some (.inl i))) < p.pos (e none)) ∧
  (∀ i, p.pos (e none) < p.pos (e (some (.inr i))))

def middle (l r : ℕ) : Fin (l+r+1) := ⟨l,by omega⟩

def around (l r : ℕ) : Option (Fin l ⊕ Fin r) ≃ Fin (l+r+1) :=
  (Equiv.optionCongr finSumFinEquiv).trans (finSuccEquiv' (middle l r)).symm

@[simp] lemma around_center (l r : ℕ) : around l r none = middle l r := by simp [around]

lemma around_left (i : Fin l) : around l r (some (.inl i)) < middle l r := by
  simp only [around,Equiv.trans_apply,Equiv.optionCongr_apply,Option.map_some,
    finSuccEquiv'_symm_some,Fin.succAbove_lt_iff]
  exact i.isLt

lemma around_right (i : Fin r) : middle l r < around l r (some (.inr i)) := by
  simp only [around,Equiv.trans_apply,Equiv.optionCongr_apply,Option.map_some,
    finSuccEquiv'_symm_some]
  have he : middle l r ≤ (finSumFinEquiv (.inr i) : Fin (l+r)).castSucc :=
    Nat.le_add_right l i.val
  rw [Fin.succAbove_of_le_castSucc _ _ he]
  exact he.trans_lt Fin.castSucc_lt_succ

namespace Marks
variable [Fintype ι] (p : Marks ι n)

include p in
lemma card_le : Fintype.card ι ≤ n := by
  let a : ι → Fin n := fun i => ⟨p.pos i,p.upper i⟩
  simpa using Fintype.card_le_of_injective a (fun _ _ h => p.inj (congrArg Fin.val h))

lemma arrange (h : Fintype.card ι = l+r+1) :
    ∃ e : Option (Fin l ⊕ Fin r) ≃ ι, Partition p e ∧
      ∀ i, i = e none ↔ (Fintype.card {j // p.pos j < p.pos i}) = l := by
  let _ : LinearOrder ι := LinearOrder.lift' p.pos p.inj
  let b := Fintype.orderIsoFinOfCardEq ι h
  let e := (around l r).trans b.toEquiv
  have first (i : Fin l) : p.pos (e (some (.inl i))) < p.pos (e none) := by
    change b (around l r (some (.inl i))) < b (around l r none)
    rw [around_center]
    exact b.strictMono (around_left i)
  have last (i : Fin r) : p.pos (e none) < p.pos (e (some (.inr i))) := by
    change b (around l r none) < b (around l r (some (.inr i)))
    rw [around_center]
    exact b.strictMono (around_right i)
  have cnt (i : ι) : Fintype.card {j // p.pos j < p.pos i} = (b.symm i).val := by
    let u : {j // p.pos j < p.pos i} ≃ Fin (b.symm i).val := {
      toFun j := ⟨(b.symm j.val).val,b.symm.strictMono (show j.val < i from j.property)⟩
      invFun k := ⟨b ⟨k.val,k.isLt.trans (b.symm i).isLt⟩,
        show b _ < i from b.lt_symm_apply.mp (show _ < b.symm i from k.isLt)⟩
      left_inv := by intro j; apply Subtype.ext; exact b.apply_symm_apply _
      right_inv := by intro k; apply Fin.ext; exact congrArg (@Fin.val (l+r+1)) (b.symm_apply_apply ⟨k.val,k.isLt.trans (b.symm i).isLt⟩) }
    simpa using Fintype.card_congr u
  refine ⟨e,⟨first,last⟩,fun i => ?_⟩
  rw [cnt]
  change i = b (around l r none) ↔ _
  rw [around_center,← b.symm_apply_eq,Fin.ext_iff]
  rfl

theorem at_index (i : ι) : ∃ (l r : ℕ) (e : Option (Fin l ⊕ Fin r) ≃ ι), Partition p e ∧ e none = i := by
  let l := Fintype.card {j // p.pos j < p.pos i}
  have hl : l < Fintype.card ι := Fintype.card_subtype_lt (x := i) (lt_irrefl _)
  let r := Fintype.card ι - l - 1
  obtain ⟨e,h,h'⟩ := p.arrange (show Fintype.card ι = l+r+1 by unfold r; omega)
  exact ⟨_,_,e,h,((h' i).mpr rfl).symm⟩

theorem median (hk : 0 < Fintype.card ι) :
    ∃ (l r : ℕ) (e : Option (Fin l ⊕ Fin r) ≃ ι), Partition p e ∧ l ≤ r+1 ∧ r ≤ l+1 := by
  let l := (Fintype.card ι - 1)/2
  let r := Fintype.card ι - l - 1
  obtain ⟨e,h,_⟩ := p.arrange (show Fintype.card ι = l+r+1 by unfold r l; omega)
  exact ⟨_,_,e,h,by unfold r l; omega,by unfold r l; omega⟩

end Marks
end Gaps

end TensorOS
