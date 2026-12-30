module

public import TensorOS.NewtonBox

@[expose] public section

/-!
# Exact interpolation on a finite-dimensional grid

At a grid point the multivariate series reduces to a finite sum. Its
inversion is a product of the one-variable triangular identities.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

lemma multWeight_zero {m j : ι → ℕ} (h : ¬ j ≤ m) : multWeight m j = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, j i ≤ m i from h)
  exact prod_eq_zero (mem_univ i) (weight_zero (lt_of_not_ge hi))

lemma multBasis_zero {k m : ι → ℕ} (h : ¬ m ≤ k) : multBasis m (a ∘ k) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, m i ≤ k i from h)
  exact prod_eq_zero (mem_univ i) (basis_vanish (lt_of_not_ge hi))

lemma multInverse (k j : ι → ℕ) :
    (∑ m ∈ box k, multBasis m (a ∘ k) * multWeight m j) = if j = k then 1 else 0 := by
  simp only [multBasis,multWeight,← prod_mul_distrib,comp_apply]
  rw [box_prod k (fun i m => basis m (a (k i)) * weight m (j i))]
  simp only [inverse,Fintype.prod_ite_zero,prod_const_one,funext_iff]

lemma enlarge {m k : ι → ℕ} (h : m ≤ k) (f : (ι → ℕ) → ℂ) :
    multCoeff m f = ∑ j ∈ box k, multWeight m j * f j := by
  apply sum_subset (box_mono h)
  intro j _ hj
  rw [multWeight_zero (mt mem_box.mpr hj),zero_mul]

theorem grid (f : (ι → ℕ) → ℂ) (k : ι → ℕ) :
    ∑ m ∈ box k, multBasis m (a ∘ k) * multCoeff m f = f k := by
  calc
    _ = ∑ m ∈ box k, ∑ j ∈ box k, multBasis m (a ∘ k) * multWeight m j * f j := by
      refine sum_congr rfl fun m hm => ?_
      rw [enlarge (mem_box.mp hm),mul_sum]
      simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul,multInverse,ite_mul,one_mul,zero_mul,sum_ite_eq',
        mem_box.mpr (le_refl k),ite_true]

lemma multCoeff_linear {m : ι → ℕ} {M : ℕ} (hm : ∀ i, m i ≤ M)
    {f : (ι → ℕ) → ℂ} {B : ℝ} (hb : ∀ j, ‖f j‖ ≤ B) :
    ‖multCoeff m f‖ ≤ B * Real.exp (Fintype.card ι * (8*(M:ℝ))) := by
  have hp : 0 ≤ B := (norm_nonneg _).trans (hb (fun _ => 0))
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ box m, B * ‖multWeight m j‖ := by
      apply sum_le_sum
      intro j _
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ hp
      simp only [multWeight,norm_prod]
      rw [box_prod m (fun i k => ‖weight (m i) k‖)]
      simpa using Finset.prod_le_prod₀ (s := univ)
        (fun i _ => sum_nonneg (fun k _ => norm_nonneg (weight (m i) k)))
        (fun i _ => linear_weight (hm i))

lemma multCoeff_crude {m : ι → ℕ} {M : ℕ} (hm : ∀ i, m i ≤ M)
    {f : (ι → ℕ) → ℂ} {B : ℝ} (hb : ∀ j, ‖f j‖ ≤ B) :
    ‖multCoeff m f‖ ≤ B * Real.exp (Fintype.card ι * ((M:ℝ)+5)^2) := by
  have hp : 0 ≤ B := (norm_nonneg _).trans (hb (fun _ => 0))
  apply (multCoeff_linear hm hb).trans
  apply mul_le_mul_of_nonneg_left _ hp
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

end Newton

end TensorOS
