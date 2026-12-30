module

public import TensorOS.LogConvex
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# A discrete log-convexity lemma with a prescribed exponential rate

A polynomial prefactor in the long-distance estimate disappears entirely
from the one-step conclusion. The argument permits zero vectors.
-/

noncomputable section
open scoped Real

namespace TensorOS
open scoped InnerProductSpace
namespace Hankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ℕ → H} {d : ℝ}

theorem one_step (hd : 0 < d)
    (h : ∀ n, ⟪v (n+1),v (n+1)⟫_ℂ = ⟪v n,v (n+2)⟫_ℂ)
    (hp : Polynomial (fun n => ‖v n‖^2 / d^n)) :
    ‖v 1‖^2 ≤ d * ‖v 0‖^2 := by
  have hl (n : ℕ) : (‖v (n+1)‖^2 / d^(n+1))^2 ≤
      (‖v n‖^2 / d^n) * (‖v (n+2)‖^2 / d^(n+2)) := by
    have hh := norm_inner_le_norm (𝕜 := ℂ) (v n) (v (n+2))
    rw [← h,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at hh
    rw [div_pow,div_mul_div_comm,← mul_pow,← pow_mul d,← pow_add,show (n+1)*2 = n+(n+2) by omega]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hh 2) (by positivity)
  have ht := logconvex_bound (f := fun n => ‖v n‖^2 / d^n) (fun n => by positivity) hl hp
  rw [pow_zero,div_one,pow_one] at ht
  exact (div_le_iff₀' hd).mp ht

theorem combination {ι : Type} (x : ι → ℕ → H) (hd : 0 < d)
    (h : ∀ i j n, ⟪x i (n+1),x j (n+1)⟫_ℂ = ⟪x i n,x j (n+2)⟫_ℂ)
    (hg : ∀ i n, ‖x i n‖^2 ≤ d^n * ‖x i 0‖^2) (s : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ s, c i • x i 1‖^2 ≤ d * ‖∑ i ∈ s, c i • x i 0‖^2 := by
  apply one_step (v := fun n => ∑ i ∈ s, c i • x i n) hd
  · intro n
    simp only [sum_inner,inner_sum,inner_smul_right,inner_smul_left,h]
  · refine ⟨s.card * ∑ i ∈ s, ‖c i‖^2 * ‖x i 0‖^2,0,fun n _ => ?_⟩
    rw [pow_zero,mul_one,div_le_iff₀ (by positivity),mul_assoc,Finset.sum_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    apply sq_sum_le_card_mul_sum_sq.trans
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    rw [norm_smul,mul_pow,mul_assoc,mul_comm (‖x i 0‖^2)]
    exact mul_le_mul_of_nonneg_left (hg i n) (sq_nonneg _)

end Hankel

end TensorOS
