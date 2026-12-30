module

public import TensorOS.HardyWeights

@[expose] public section

/-!
# Uniform contraction and near-boundary control of the Blaschke factors
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Hardy
open Finset Metric
variable {m n k j : ℕ} {x y R : ℝ} {z : ℂ}
lemma identity (x : ℝ) (z : ℂ) :
    ‖1-x*z‖^2 - ‖z-(x:ℂ)‖^2 = (1-x^2)*(1-‖z‖^2) := by
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma defect (hx : x ∈ interval) (hz : ‖z‖ ≤ 1) :
    (1-‖factor x z‖^2)*‖1-x*z‖^2 = (1-x^2)*(1-‖z‖^2) := by
  rw [← identity,factor,norm_div,div_pow,sub_mul,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (den_ne hx hz)))]

lemma node_sq (hx : x ∈ interval) : 1/2 ≤ 1-x^2 := by
  nlinarith [hx.1,hx.2]

lemma factor_le_one (hx : x ∈ interval) (hz : ‖z‖ ≤ 1) : ‖factor x z‖ ≤ 1 := by
  rw [factor,norm_div,div_le_iff₀ (norm_pos_iff.mpr (den_ne hx hz)),one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hh : 0 ≤ (1-x^2)*(1-‖z‖^2) :=
    mul_nonneg (by linarith [node_sq hx]) (by nlinarith [norm_nonneg z])
  rw [← identity] at hh
  exact sub_nonneg.mp hh

def decay (R : ℝ) := (1+R)/2

lemma decay_mem (hr : 0 ≤ R) (ht : R < 1) : 0 < decay R ∧ decay R < 1 := by
  unfold decay
  constructor <;> linarith

lemma factor_bound (hx : x ∈ interval) (hz : ‖z‖ ≤ R) (ht : R < 1) :
    ‖factor x z‖ ≤ decay R := by
  have hu := hz.trans ht.le
  have hh : ‖1-x*z‖ ≤ 9/8 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul]
    linarith [mul_le_mul (small hx) hu (norm_nonneg _) (by norm_num)]
  have ha := factor_le_one hx hu
  have he := calc
    (63/64)*(1-‖z‖^2) ≤ (1-x^2)*(1-‖z‖^2) := mul_le_mul_of_nonneg_right
      (by nlinarith [hx.1,hx.2]) (by nlinarith [norm_nonneg z])
    _ = _ := (defect hx hu).symm
    _ ≤ (1-‖factor x z‖^2)*(9/8)^2 := mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg (1-x*z)]) (by nlinarith [norm_nonneg (factor x z)])
  have hd : 3/4*(1-‖z‖^2) ≤ 1-‖factor x z‖^2 := by
    nlinarith [norm_nonneg z]
  apply le_trans _ (show (1+‖z‖)/2 ≤ decay R by unfold decay; linarith)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [norm_nonneg z]

lemma basis_bound (hz : ‖z‖ ≤ R) (ht : R < 1) (m : ℕ) :
    ‖basis m z‖ ≤ 2*(decay R)^m := by
  rw [basis,norm_mul,mul_comm]
  refine mul_le_mul (adjust_bound m (hz.trans ht.le)) ?_ (norm_nonneg _) zero_le_two
  rw [product,norm_prod]
  simpa only [prod_const,card_range] using Finset.prod_le_prod₀
    (s := range m) (fun i _ => norm_nonneg _) (fun i _ => factor_bound (node_mem i) hz ht)

lemma factor_lower_disk (hx : x ∈ interval) (hz : ‖z‖ ≤ 1) :
    1-4*(1-‖z‖) ≤ ‖factor x z‖ := by
  have h := factor_le_one hx hz
  have he := calc
    (1-‖factor x z‖^2)*(1/2) ≤ (1-‖factor x z‖^2)*‖1-x*z‖^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [denom hx hz]) (by nlinarith [norm_nonneg (factor x z)])
    _ = _ := defect hx hz
    _ ≤ 1*(2*(1-‖z‖)) := mul_le_mul (sub_le_self _ (sq_nonneg x))
      (by nlinarith [sq_nonneg (1-‖z‖)]) (by nlinarith [norm_nonneg z]) zero_le_one
  nlinarith [norm_nonneg (factor x z)]

end Hardy

end TensorOS
