module

public import TensorOS.DiskApproximants

@[expose] public section

/-!
# Compensating the amplification of errors in signed Gram sums
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace DiskGram
open Finset
variable {C : ℝ} {K L : ℕ → ℕ → ℂ} {z : ℂ} {N : ℕ}

def cost (z : ℂ) (N : ℕ) := ∑ j ∈ range N, ‖coefficient z N j‖

def scale (z : ℂ) (N : ℕ) := 1/((N:ℝ)+1) / (1+cost z N ^ 2)

lemma scale_pos (z : ℂ) (N : ℕ) : 0 < scale z N := by unfold scale; positivity

lemma scale_le (z : ℂ) (N : ℕ) : scale z N ≤ 1/((N:ℝ)+1) :=
  div_le_self (by positivity) (by nlinarith [sq_nonneg (cost z N)])

lemma scale_zero (z : ℂ) : Tendsto (scale z) atTop (𝓝 0) :=
  squeeze_zero (fun i => (scale_pos z i).le) (scale_le z)
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma stable (hc : 0 ≤ C) (hb : ∀ j k, ‖K j k - L j k‖ ≤ C*scale z N) :
    ‖quadratic K z N - quadratic L z N‖ ≤ C*(1/((N:ℝ)+1)) := by
  simp only [quadratic,← sum_sub_distrib,← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range N, ∑ k ∈ range N, ‖coefficient z N j‖ *
        (‖coefficient z N k‖ * (C*scale z N)) := by
      apply sum_le_sum
      intro j _
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb j k) (norm_nonneg _)) (norm_nonneg _)
    _ = C * (cost z N ^ 2 * scale z N) := by
      simp only [← mul_sum,← sum_mul,cost]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hc
      apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (scale_pos z N).le).trans_eq
      rw [scale,mul_div_cancel₀ _ (by positivity : 1+cost z N^2 ≠ 0)]

theorem stable_limit {Q : ℕ → ℕ → ℕ → ℂ} {a : ℂ}
    (h : Tendsto (fun N => quadratic K z N) atTop (𝓝 a))
    (hc : 0 ≤ C) (hb : ∀ᶠ N in atTop, ∀ j k, ‖Q N j k - K j k‖ ≤ C*scale z N) :
    Tendsto (fun N => quadratic (Q N) z N) atTop (𝓝 a) := by
  have hs : Tendsto (fun N : ℕ => C*(1/((N:ℝ)+1))) atTop (𝓝 0) := by
    simpa using! tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp h _ (half_pos hε),hb] with N h₁ h₂ h₃
  apply (dist_triangle _ (quadratic K z N) _).trans_lt
  rw [dist_eq_norm]
  exact (add_lt_add ((stable hc h₃).trans_lt h₁) h₂).trans_eq (add_halves ε)

end DiskGram

end TensorOS
