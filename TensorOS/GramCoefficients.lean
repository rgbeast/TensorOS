module

public import TensorOS.Cayley
public import TensorOS.GramAnalytic

@[expose] public section

/-!
# Bounds on signed sums of vectors from their two-variable Gram kernel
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

structure Regular (K : ℂ → ℂ → ℂ) : Prop where
  first : ∀ z ∈ disk, DifferentiableOn ℂ (fun w => K w z) disk
  second : ∀ w ∈ disk, DifferentiableOn ℂ (K w) disk
  bound : ∃ B : ℝ, ∀ w ∈ disk, ∀ z ∈ disk, ‖K w z‖ ≤ B

def linear (v : ℕ → H) (m : ℕ) := ∑ k ∈ Finset.range (m+1), weight m k • v k

lemma linear_right (v : ℕ → H) (x : H) (m : ℕ) :
    ⟪x,linear v m⟫_ℂ = coeff m (fun k => ⟪x,v k⟫_ℂ) := by
  simp only [linear,inner_sum,inner_smul_right,coeff_eq]

lemma linear_left (v : ℕ → H) (x : H) (m : ℕ) :
    ⟪linear v m,x⟫_ℂ = coeff m (fun k => ⟪v k,x⟫_ℂ) := by
  simp only [linear,sum_inner,inner_smul_left,weight_real,coeff_eq]

def Bounded (v : ℕ → H) : Prop := ∃ C : ℝ, ∀ m, ‖linear v m‖ ≤ C

theorem Regular.bounded (h : Regular K) (he : ∀ j k, ⟪v j,v k⟫_ℂ = K (a j) (a k)) :
    Bounded v := by
  obtain ⟨B,hb⟩ := h.bound
  refine ⟨Real.sqrt (2*(2*B)),fun m => ?_⟩
  apply Real.le_sqrt_of_sq_le
  let G (w : ℂ) := coeff m (K w ∘ a)
  have hd : DifferentiableOn ℂ G disk := by
    unfold G
    simp only [coeff_eq,comp_apply]
    exact DifferentiableOn.fun_sum fun j _ => (h.first _ (a_mem j)).const_mul _
  have hu (w : ℂ) (hw : w ∈ disk) : ‖G w‖ ≤ 2*B :=
    analytic_bound (h.second w hw) (hb w hw) m
  have hi : ⟪linear v m,linear v m⟫_ℂ = coeff m (G ∘ a) := by
    rw [linear_left]
    simp only [linear_right,he,G,comp_def]
  rw [inner_self_eq_norm_sq_to_K] at hi
  have hn := analytic_bound hd hu m
  rw [← hi,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hn
  exact hn

end DiskGram

end TensorOS
