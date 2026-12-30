module

public import TensorOS.HardyStencil

@[expose] public section

/-!
# Exponential conditioning on unrestricted real sample values

The maximizing property makes the interpolation matrix triangular
with ratios at most two down each column. The finite difference lower
bound controls its diagonal.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Hardy
open Finset Metric
variable {m n k j : ℕ} {x y R : ℝ} {z : ℂ}

lemma adjust_bound (m : ℕ) (hz : ‖z‖ ≤ 1) : ‖adjust m z‖ ≤ 2 := by
  have hd : 7/8 ≤ ‖1-a m*z‖ := denom (node_mem _) hz
  rw [adjust,norm_div,div_le_iff₀ (by linarith)]
  have hu := norm_sub_le (1:ℂ) (a m * a m)
  rw [norm_one,norm_mul] at hu
  linarith [mul_le_mul (norm_a m) (norm_a m) (norm_nonneg _) (by norm_num)]

lemma column (m k : ℕ) : ‖basis m (a k)‖ ≤ 2 * ‖product m (a m)‖ := by
  rw [basis,norm_mul,mul_comm]
  exact mul_le_mul (adjust_bound m (inside _)) (maximal m (node_mem k)) (norm_nonneg _) (by norm_num)

def columnSum (m j : ℕ) := 1 + ∑ i ∈ range m, 2 * ‖product i (a i) * weight i j‖

lemma diagonal (m j : ℕ) : ‖product m (a m) * weight m j‖ ≤ columnSum m j := by
  have he := inverse m j
  rw [sum_range_succ,basis_self,add_comm] at he
  rw [eq_sub_of_add_eq he]
  apply (norm_sub_le _ _).trans
  refine add_le_add (by split <;> simp) ((norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (column i m) (norm_nonneg _)

lemma columnSum_le (m j : ℕ) : columnSum m j ≤ 3^m := by
  induction m with
  | zero => simp [columnSum]
  | succ m ih =>
    have he := diagonal m j
    rw [columnSum,sum_range_succ,pow_succ]
    unfold columnSum at ih he
    linarith

theorem weight_bound (m j : ℕ) : ‖weight m j‖ ≤ (48*Real.exp 1)^m := by
  calc
    _ = 1 * ‖weight m j‖ := by rw [one_mul]
    _ ≤ (16*Real.exp 1)^m * ‖product m (a m)‖ * ‖weight m j‖ :=
      mul_le_mul_of_nonneg_right (lower m) (norm_nonneg _)
    _ ≤ (16*Real.exp 1)^m * 3^m := by
      rw [mul_assoc,← norm_mul]
      exact mul_le_mul_of_nonneg_left ((diagonal m j).trans (columnSum_le m j)) (by positivity)
    _ = _ := by rw [← mul_pow];congr 1;ring

theorem total_weight (m : ℕ) :
    (∑ j ∈ range (m+1), ‖weight m j‖) ≤ (96*Real.exp 1)^m := by
  apply (sum_le_sum (s := range (m+1)) (fun j _ => weight_bound m j)).trans
  rw [sum_const,card_range,nsmul_eq_mul,show 96*Real.exp 1 = 2*(48*Real.exp 1) by ring,
    mul_pow 2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m))

end Hardy

end TensorOS
