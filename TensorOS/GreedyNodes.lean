module

public import TensorOS.MonicDifference

@[expose] public section

/-!
# Real nodes chosen by maximizing a finite Blaschke product
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Hardy
open Finset Metric
variable {m n k j : ℕ} {x y R : ℝ} {z : ℂ}

def factor (x : ℝ) (z : ℂ) := (z-x)/(1-x*z)

lemma small (hx : x ∈ interval) : ‖(x:ℂ)‖ ≤ 1/8 := by
  rw [Complex.norm_real,Real.norm_of_nonneg hx.1]
  exact hx.2

lemma denom (hx : x ∈ interval) (hz : ‖z‖ ≤ 1) : 7/8 ≤ ‖1-x*z‖ := by
  have ht := norm_sub_norm_le (1:ℂ) (x*z)
  rw [norm_one,norm_mul] at ht
  linarith [mul_le_mul (small hx) hz (norm_nonneg _) (by norm_num)]

lemma den_ne (hx : x ∈ interval) (hz : ‖z‖ ≤ 1) : 1-x*z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denom hx hz))

lemma factor_lower (hx : x ∈ interval) (hy : y ∈ interval) :
    |y-x| ≤ ‖factor x y‖ := by
  have hz := den_ne hx ((small hy).trans (by norm_num))
  rw [factor,norm_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    le_div_iff₀ (norm_pos_iff.mpr hz)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [mul_le_mul hx.2 hy.2 hy.1 (by norm_num)],
    sub_le_self _ (mul_nonneg hx.1 hy.1)⟩

def partialProduct (v : ℕ → interval) (n : ℕ) (z : ℂ) :=
  ∏ i ∈ range n, factor (v i) z

lemma maximum (v : ℕ → interval) (n : ℕ) :
    ∃ x : interval, ∀ y ∈ interval, ‖partialProduct v n y‖ ≤ ‖partialProduct v n x.val‖ := by
  have hc : ContinuousOn (fun y : ℝ => ‖partialProduct v n y‖) interval := by
    apply ContinuousOn.norm
    refine continuousOn_finsetProd _ (fun i _ => ?_)
    exact (Complex.continuous_ofReal.continuousOn.sub continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul Complex.continuous_ofReal.continuousOn))
      fun y hy => den_ne (v i).property ((small hy).trans (by norm_num))
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn
    (show interval.Nonempty from ⟨0,le_rfl,by norm_num⟩) hc
  exact ⟨⟨x,hx⟩,fun _ h => he h⟩

def rule (n : ℕ) (f : ∀ i, i < n → interval) : interval :=
  (maximum (fun i => if h : i < n then f i h else ⟨0,le_rfl,by norm_num⟩) n).choose

def picks (n : ℕ) : interval := Nat.strongRecOn (motive := fun _ => interval) n rule

def node (n : ℕ) : ℝ := picks n
def a (n : ℕ) : ℂ := node n

def product (n : ℕ) (z : ℂ) := ∏ i ∈ range n, factor (node i) z

lemma node_mem (n : ℕ) : node n ∈ interval := (picks n).property
lemma norm_a (n : ℕ) : ‖a n‖ ≤ 1/8 := small (node_mem n)
lemma inside (n : ℕ) : ‖a n‖ ≤ 1 := (norm_a n).trans (by norm_num)

lemma maximal (n : ℕ) (hx : x ∈ interval) : ‖product n x‖ ≤ ‖product n (a n)‖ := by
  let v := fun i => if _ : i < n then picks i else (⟨0,le_rfl,by norm_num⟩ : interval)
  have he : picks n = (maximum v n).choose := Nat.strongRecOn_eq rule n
  have hf (z : ℂ) : product n z = partialProduct v n z := by
    refine prod_congr rfl fun i hi => ?_
    simp [v,mem_range.mp hi,node]
  rw [hf,hf,a,node,he]
  exact (maximum v n).choose_spec x hx

theorem lower (n : ℕ) : 1 ≤ (16*Real.exp 1)^n * ‖product n (a n)‖ := by
  apply monic_lower node
  intro x hx
  apply le_trans _ (maximal n hx)
  rw [product,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => factor_lower (node_mem i) hx)

lemma prod_ne (n : ℕ) : product n (a n) ≠ 0 := by
  intro he
  have hm := lower n
  norm_num [he] at hm

lemma a_ne (h : j < k) : a k ≠ a j := by
  intro he
  apply prod_ne k
  exact prod_eq_zero (mem_range.mpr h) (by rw [he];simp [factor,a])

end Hardy

end TensorOS
