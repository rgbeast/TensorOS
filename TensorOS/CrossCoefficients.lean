module

public import TensorOS.RealSliceBound

@[expose] public section

/-!
# Adding a complex variable to a bounded analytic family
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Cross
open Metric
open Complex (I)
variable {C R B L : ℝ} {z : ℂ}
variable {ι : Type} [Fintype ι] {x : ι → ℝ} {w : ι → ℂ}
open Newton (asComplex disk)
open Hardy (a basis coeff)
variable {G : (ι → ℂ) → ℕ → ℂ}

def BranchData (G : (ι → ℂ) → ℕ → ℂ) (R B : ℝ) : Prop :=
  (∀ j, DifferentiableOn ℂ (fun w => G w j) (ball 0 R)) ∧
  (∀ w, ‖w‖ < R → ∀ j, ‖G w j‖ ≤ B) ∧
    ∀ u : ι → ℝ, ‖u‖ < R →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧
        (∀ v ∈ disk, ‖g v‖ ≤ B) ∧ G (asComplex u) = g ∘ a

namespace BranchData

lemma coeff_diff (h : BranchData G R B) (m : ℕ) :
    DifferentiableOn ℂ (fun w => coeff m (G w)) (ball 0 R) := by
  simp_rw [Hardy.coeff_eq]
  exact DifferentiableOn.fun_sum fun j _ => (h.1 j).const_mul _

lemma coeff_bound (h : BranchData G R B) (hb : 0 ≤ B) (hw : ‖w‖ < R/256) (m : ℕ) :
    ‖coeff m (G w)‖ ≤ 2*B*(8/7)^m := by
  have hd (u : ι → ℝ) (hu : ‖u‖ < R) : ‖coeff m (G (asComplex u))‖ ≤ 2*B := by
    obtain ⟨g,hg,hg',he⟩ := h.2.2 u hu
    rw [he]
    exact Hardy.analytic_bound hg hg' m
  have hc (v : ι → ℂ) (hv : ‖v‖ < R) :
      ‖coeff m (G v)‖ ≤ 2*B*Real.exp (8*(m:ℝ)) := by
    rw [Hardy.coeff_eq,mul_comm (2*B)]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (Newton.linear_weight (le_refl m)) (by positivity : 0 ≤ 2*B))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [h.2.1 v hv j]) (norm_nonneg _)
  refine (propagate (h.coeff_diff m) (by positivity) (by positivity) hd hc hw).trans ?_
  rw [show 8*(m:ℝ)/64 = m*(1/8:ℝ) by ring,Real.exp_nat_mul]
  have he : Real.exp (1/8) ≤ 8/7 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  gcongr

end BranchData

def piece (G : (ι → ℂ) → ℕ → ℂ) (w : ι → ℂ) (z : ℂ) (m : ℕ) :=
  basis m z * coeff m (G w)

def prolong (G : (ι → ℂ) → ℕ → ℂ) (w : ι → ℂ) (z : ℂ) := ∑' m, piece G w z m

theorem BranchData.piece_le (h : BranchData G R B) (hb : 0 ≤ B)
    (hw : ‖w‖ < R/256) (hz : ‖z‖ ≤ 1/4) (m : ℕ) :
    ‖piece G w z m‖ ≤ 4*B*((5:ℝ)/7)^m := by
  rw [piece,norm_mul]
  have hh := Hardy.basis_bound hz (by norm_num) m
  refine (mul_le_mul hh (h.coeff_bound hb hw m) (norm_nonneg _) ?_).trans ?_
  · unfold Hardy.decay; positivity
  rw [mul_mul_mul_comm,← mul_pow,show Hardy.decay (1/4)*(8/7) = 5/7 by unfold Hardy.decay; norm_num]
  exact le_of_eq (by ring)

end Cross

end TensorOS
