module

public import TensorOS.DiskKernel

@[expose] public section

/-!
# Finite interpolation coefficients and norm convergence in a Hilbert space
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace DiskGram
open Metric Newton
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v u : ℕ → H} {K : ℂ → ℂ → ℂ} {z w : ℂ}
open Finset

def coefficient (z : ℂ) (N j : ℕ) := ∑ m ∈ range N, basis m z * weight m j

def sectionSum (z : ℂ) (N : ℕ) (v : ℕ → H) := ∑ j ∈ range N, coefficient z N j • v j

lemma sectionSum_eq (z : ℂ) (N : ℕ) (v : ℕ → H) :
    sectionSum z N v = ∑ m ∈ range N, basis m z • linear v m := by
  simp only [sectionSum,coefficient,Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [linear,Finset.smul_sum]
  simp only [mul_smul]
  symm
  refine sum_subset (range_mono (mem_range.mp hm)) fun j _ hj => ?_
  rw [weight_zero (by simp at hj;omega : m < j),zero_smul,smul_zero]

theorem Bounded.approximate [CompleteSpace H] (h : Bounded v) (hz : z ∈ disk) :
    Tendsto (fun N => sectionSum z N v) atTop (𝓝 (series v z)) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨hp,ht⟩ := Hardy.decay_mem (norm_nonneg _) (mem_ball_zero_iff.mp hz)
  have hs : Summable (fun m => basis m z • linear v m) := by
    refine Summable.of_norm_bounded (g := fun m => 2*(decay ‖z‖)^m*C)
      (((summable_geometric_of_lt_one hp.le ht).mul_left 2).mul_right C) fun m => ?_
    rw [norm_smul]
    exact mul_le_mul (Hardy.basis_bound le_rfl (mem_ball_zero_iff.mp hz) _) (hC m)
      (norm_nonneg _) (by positivity)
  simp only [sectionSum_eq]
  exact hs.hasSum.tendsto_sum_nat

def quadratic (K : ℕ → ℕ → ℂ) (z : ℂ) (N : ℕ) :=
  ∑ j ∈ range N, ∑ k ∈ range N, conj (coefficient z N j) * (coefficient z N k * K j k)

theorem sectionSum_gram (v : ℕ → H) (z : ℂ) (N : ℕ) :
    quadratic (fun j k => ⟪v j,v k⟫_ℂ) z N = ⟪sectionSum z N v,sectionSum z N v⟫_ℂ := by
  rw [sectionSum,sum_inner]
  simp only [quadratic,inner_sum,inner_smul_right,inner_smul_left,mul_left_comm]

theorem Bounded.value [CompleteSpace H] (h : Bounded v) (hz : z ∈ disk) :
    Tendsto (fun N => quadratic (fun j k => ⟪v j,v k⟫_ℂ) z N) atTop
      (𝓝 (‖series v z‖ ^ 2 : ℂ)) := by
  simp only [sectionSum_gram]
  have he := (h.approximate hz).inner (𝕜 := ℂ) (h.approximate hz)
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal] at he
  exact he

end DiskGram

end TensorOS
