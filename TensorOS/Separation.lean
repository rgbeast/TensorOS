module

public import TensorOS.Schedule
public import TensorOS.Packets

@[expose] public section

/-!
# Cutting an ordered schedule into a reflected pair

The seam moves with the real times on the left. Relative to this seam
the two packets depend on disjoint sets of variables. The same identity
is used for a cut at a variable gap and for an unmarked central gap.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Gaps
open JointVacuum (join_order)
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] {n m : ℕ}

def Pasted (p : Marks ι (n+m)) (L : Marks α n) (R : Marks β m)
    (t : ι → ℝ) (x : α → ℝ) (y : β → ℝ) (s : ℝ) :=
  ∀ j, p.extra t j = (if n ≤ j then s else 0) +
    ((∑ i, if n - L.pos i ≤ j then x i else 0) +
      ∑ i, if n + R.pos i ≤ j then y i else 0)

def seamTime (n : ℕ) (δ : ℝ) (x : α → ℝ) := 2*n*δ + ∑ i, x i

def arrange (a : Fin n → ℝ) (b : Fin m → ℝ) (c s : ℝ) :=
  joined (fun i => c - a i) (fun i => c + s + b i)

namespace Pasted
variable {p : Marks ι (n+m)} {L : Marks α n} {R : Marks β m}
    {t : ι → ℝ} {x : α → ℝ} {y : β → ℝ} {s : ℝ}

lemma earlier (h : Pasted p L R t x y s) (i : Fin n) :
    p.extra t i.val = (∑ j, x j) - L.extra x i.rev.val := by
  rw [h,ite_eq_right (not_le.mpr i.isLt)]
  have hr (j) : ¬ n + R.pos j ≤ i.val := by omega
  simp only [hr,ite_false,Finset.sum_const_zero,add_zero,zero_add]
  rw [Marks.extra,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hj := L.upper j
  simp only [Fin.val_rev]
  split <;> split <;> first | ring1 | omega

lemma later (h : Pasted p L R t x y s) (i : Fin m) :
    p.extra t (n+i.val) = s + ((∑ j, x j) + R.extra y i.val) := by
  rw [h,ite_eq_left (Nat.le_add_right _ _)]
  have hl (j) : n - L.pos j ≤ n+i.val := by omega
  simp only [hl,ite_true,add_le_add_iff_left,Marks.extra]

theorem stamp_eq (h : Pasted p L R t x y s) (δ : ℝ) :
    p.stamp δ t = arrange (L.stamp δ x) (R.stamp δ y) (seamTime n δ x) s := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    simp only [arrange,joined,join_order,Fin.append_left,comp_apply,Marks.stamp,
      Fin.val_castAdd,h.earlier,seamTime]
    have he : (i.rev.val:ℝ) + i.val + 1 = n := by
      exact_mod_cast (show i.rev.val + i.val + 1 = n by rw [Fin.val_rev]; omega)
    linear_combination 2*δ*he
  | right i =>
    simp only [arrange,joined,join_order,Fin.append_right,Marks.stamp,Fin.val_natAdd,h.later,
      seamTime,Nat.cast_add]
    ring

end Pasted

namespace Marks

def double (L : Marks α n) : Marks (α ⊕ α) (n+n) where
  pos := Sum.elim (fun i => n-L.pos i) (fun i => n+L.pos i)
  lower := by
    rintro (i|i) <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · exact Nat.sub_pos_of_lt (L.upper i)
    · exact Nat.add_pos_right _ (L.lower i)
  upper := by
    rintro (i|i) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
      have := L.upper i <;> omega
  inj := by
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl,Sum.elim_inr] at h
    · exact congrArg Sum.inl (L.inj (by have := L.upper i; have := L.upper j; omega))
    · have := L.lower j; omega
    · have := L.lower i; omega
    · exact congrArg Sum.inr (L.inj (by omega))

lemma double_pasted (L : Marks α n) (t : α ⊕ α → ℝ) :
    Pasted L.double L L t (t ∘ Sum.inl) (t ∘ Sum.inr) 0 := by
  intro j
  rw [extra,Fintype.sum_sum_type]
  simp [double]
  rfl

end Marks
end Gaps

end TensorOS
