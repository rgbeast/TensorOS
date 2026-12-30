module

public import TensorOS.Marks

@[expose] public section

/-!
# Real schedules with a fixed margin between adjacent supports

Each field has a base center (2i+1)δ and each active gap adds its
time to every center to its right. All reflected copies will use
the same margin δ.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Gaps
open Finset
variable {ι : Type} [Fintype ι] {n : ℕ} {δ : ℝ}

def Safe (δ : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, δ ≤ x i) ∧ ∀ i j, i < j → x i + 2*δ ≤ x j

namespace Marks
variable (p : Marks ι n)

def extra (t : ι → ℝ) (i : ℕ) := ∑ j, if p.pos j ≤ i then t j else 0

def stamp (δ : ℝ) (t : ι → ℝ) (i : Fin n) :=
  (2*(i.val:ℝ)+1)*δ + p.extra t i.val

lemma extra_nonneg {t : ι → ℝ} (ht : Newton.positive t) (i : ℕ) : 0 ≤ p.extra t i :=
  sum_nonneg fun j _ => ite_nonneg (ht j).le le_rfl

lemma extra_mono {t : ι → ℝ} (ht : Newton.positive t) : Monotone (p.extra t) := by
  intro i j hij
  apply sum_le_sum
  intro a _
  by_cases h : p.pos a ≤ i
  · rw [ite_eq_left h,ite_eq_left (h.trans hij)]
  rw [ite_eq_right h]
  exact ite_nonneg (ht a).le le_rfl

lemma safe (hd : 0 < δ) {t : ι → ℝ} (ht : Newton.positive t) : Safe δ (p.stamp δ t) := by
  constructor
  · intro i
    rw [stamp]
    nlinarith [p.extra_nonneg ht i.val,mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hd.le]
  intro i j hij
  have he : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  rw [stamp,stamp]
  linarith [p.extra_mono ht (show i.val ≤ j.val from hij.le),mul_le_mul_of_nonneg_right he hd.le]

lemma bounded (hd : 0 < δ) (j : ι → ℕ) (i : Fin n) :
    p.stamp δ (Newton.sample ∘ j) i ≤ n * (2*δ+2) := by
  have hb : p.extra (Newton.sample ∘ j) i.val ≤ (Fintype.card ι:ℝ)*2 := by
    rw [extra]
    apply le_trans (b := ∑ _k : ι, (2:ℝ))
    · refine sum_le_sum fun k _ => ?_
      split
      · exact (Newton.sample_mem _).2.le
      norm_num
    simp
  have hj : (Fintype.card ι:ℝ) ≤ n := by exact_mod_cast p.card_le
  have hi : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rw [stamp]
  linarith [mul_le_mul_of_nonneg_right hi hd.le]

lemma stamp_continuous (δ : ℝ) : Continuous (p.stamp δ) := by
  refine continuous_pi fun i => continuous_const.add ?_
  apply continuous_finsetSum
  intro j _
  by_cases h : p.pos j ≤ i.val
  · simp only [ite_eq_left h];exact continuous_apply j
  simp only [ite_eq_right h];exact continuous_const

end Marks
end Gaps

end TensorOS
