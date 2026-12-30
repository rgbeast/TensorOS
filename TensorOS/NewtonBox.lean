module

public import TensorOS.Cayley

@[expose] public section

/-!
# Finite multivariate sampling boxes and product stencils

All coordinates have the same node sequence, but the degrees can
vary. Splitting the index type performs the two finite sums needed
by the reflected Gram identity.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def box (m : ι → ℕ) := Fintype.piFinset fun i => range (m i + 1)

lemma mem_box {m j : ι → ℕ} : j ∈ box m ↔ j ≤ m := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_range,Nat.lt_succ_iff]
  rfl

lemma box_mono {m n : ι → ℕ} (h : m ≤ n) : box m ⊆ box n :=
  fun _ hj => mem_box.mpr ((mem_box.mp hj).trans h)

lemma box_prod {A : Type} [CommSemiring A] (m : ι → ℕ) (f : ι → ℕ → A) :
    (∑ j ∈ box m, ∏ i, f i (j i)) = ∏ i, ∑ k ∈ range (m i+1), f i k :=
  (prod_univ_sum _ _).symm

lemma box_equiv (e : κ ≃ ι) (m : ι → ℕ) (f : (ι → ℕ) → ℂ) :
    (∑ j ∈ box m, f j) = ∑ j ∈ box (m ∘ e), f (j ∘ e.symm) := by
  refine sum_bij (fun j _ => j ∘ e) ?_ ?_ ?_ ?_
  · exact fun _ hj => mem_box.mpr fun _ => mem_box.mp hj _
  · intro j _ k _ h
    exact funext fun i => by simpa using congrFun h (e.symm i)
  · refine fun j hj => ⟨j ∘ e.symm,mem_box.mpr fun i => ?_,?_⟩
    · simpa using mem_box.mp hj (e.symm i)
    · exact funext fun i => by simp
  · exact fun _ _ => congrArg f (funext fun i => by simp)

lemma box_sum (m : ι ⊕ κ → ℕ) (f : (ι ⊕ κ → ℕ) → ℂ) :
    (∑ j ∈ box m, f j) = ∑ x ∈ box (m ∘ Sum.inl), ∑ y ∈ box (m ∘ Sum.inr),
      f (Sum.elim x y) := by
  rw [← sum_product']
  refine sum_bij (fun j _ => (j ∘ Sum.inl,j ∘ Sum.inr)) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_product.mpr ⟨mem_box.mpr fun _ => mem_box.mp hj _,
      mem_box.mpr fun _ => mem_box.mp hj _⟩
  · intro j _ k _ he
    funext i
    cases i with
    | inl x => exact congrFun (congrArg Prod.fst he) x
    | inr y => exact congrFun (congrArg Prod.snd he) y
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact ⟨Sum.elim x y,mem_box.mpr fun
      | .inl i => mem_box.mp hx i
      | .inr i => mem_box.mp hy i, rfl⟩
  · exact fun _ _ => congrArg f (funext fun i => by cases i <;> rfl)

lemma box_option (m : Option ι → ℕ) (f : (Option ι → ℕ) → ℂ) :
    (∑ j ∈ box m, f j) = ∑ k ∈ range (m none + 1), ∑ x ∈ box (m ∘ some),
      f (fun i => i.elim k x) := by
  rw [← sum_product']
  refine sum_bij (fun j _ => (j none,j ∘ some)) ?_ ?_ ?_ ?_
  · exact fun _ hj => mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp hj none)),
      mem_box.mpr fun _ => mem_box.mp hj _⟩
  · intro j _ k _ he
    funext i
    cases i with
    | none => exact congrArg Prod.fst he
    | some i => exact congrFun (congrArg Prod.snd he) i
  · rintro ⟨k,x⟩ h
    obtain ⟨hk,hx⟩ := mem_product.mp h
    exact ⟨fun i => i.elim k x,mem_box.mpr fun
      | none => Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      | some i => mem_box.mp hx i, rfl⟩
  · exact fun _ _ => congrArg f (funext fun i => by cases i <;> rfl)

def multWeight (m j : ι → ℕ) := ∏ i, weight (m i) (j i)
def multBasis (m : ι → ℕ) (w : ι → ℂ) := ∏ i, basis (m i) (w i)
def multCoeff (m : ι → ℕ) (f : (ι → ℕ) → ℂ) := ∑ j ∈ box m, multWeight m j * f j

lemma multWeight_real (m j : ι → ℕ) : conj (multWeight m j) = multWeight m j := by
  simp only [multWeight,map_prod,weight_real]

lemma multCoeff_equiv (e : κ ≃ ι) (m : ι → ℕ) (f : (ι → ℕ) → ℂ) :
    multCoeff m f = multCoeff (m ∘ e) (fun j => f (j ∘ e.symm)) := by
  rw [multCoeff,box_equiv e,multCoeff]
  apply sum_congr rfl
  intro j _
  rw [multWeight,← e.prod_comp]
  simp [multWeight]

lemma multCoeff_sum (m : ι ⊕ κ → ℕ) (f : (ι ⊕ κ → ℕ) → ℂ) :
    multCoeff m f = ∑ x ∈ box (m ∘ Sum.inl), ∑ y ∈ box (m ∘ Sum.inr),
      (multWeight (m ∘ Sum.inl) x * multWeight (m ∘ Sum.inr) y) * f (Sum.elim x y) := by
  rw [multCoeff,box_sum]
  simp only [multWeight,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,comp_apply]

lemma multCoeff_option (m : Option ι → ℕ) (f : (Option ι → ℕ) → ℂ) :
    multCoeff m f = coeff (m none)
      (fun k => multCoeff (m ∘ some) (fun x => f (fun i => i.elim k x))) := by
  rw [multCoeff,box_option,coeff_eq]
  simp only [multWeight,Fintype.prod_option,multCoeff,mul_sum,mul_assoc,comp_apply]
  rfl

end Newton

end TensorOS
