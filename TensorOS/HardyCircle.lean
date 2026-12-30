module

public import TensorOS.BlaschkeBounds

@[expose] public section

/-!
# Choice of Cauchy circles with a uniform denominator bound
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Hardy
open Finset Metric
variable {m n k j : ℕ} {x y R : ℝ} {z : ℂ}

def radius (m : ℕ) := 1 - 1 / (16 * ((m:ℝ)+1))

lemma radius_mem (m : ℕ) : 7/8 < radius m ∧ radius m < 1 := by
  unfold radius
  have hc : 0 < 16*((m:ℝ)+1) := by positivity
  constructor
  · rw [lt_sub_iff_add_lt,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hc]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact sub_lt_self _ (by positivity)

lemma product_lower (hz : 7/8 < ‖z‖) (hu : ‖z‖ ≤ 1) (m : ℕ) :
    1 - m*(4*(1-‖z‖)) ≤ ‖product m z‖ := by
  induction m with
  | zero => simp [product]
  | succ m ih =>
    rw [product_succ,norm_mul,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul ih (factor_lower_disk (node_mem m) hu)
      (by linarith) (norm_nonneg _))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (1-‖z‖))]

theorem circle_bound (m : ℕ) (hz : z ∈ sphere (0:ℂ) (radius m)) :
    1/2 ≤ ‖product m z * (z-a m)‖ := by
  rw [mem_sphere_zero_iff_norm] at hz
  obtain ⟨h₁,h₂⟩ := radius_mem m
  rw [← hz] at h₁ h₂
  have ht : 3/4 ≤ ‖product m z‖ := by
    apply le_trans _ (product_lower h₁ h₂.le _)
    rw [hz,radius,sub_sub_cancel]
    field_simp
    linarith
  have hs : 3/4 ≤ ‖z-a m‖ := by
    linarith [norm_sub_norm_le z (a m),norm_a m]
  rw [norm_mul]
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ 3/4 * (3/4)) (mul_le_mul ht hs (by norm_num) (norm_nonneg _))

theorem factor_diff (x : ℝ) (hx : x ∈ interval) (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (factor x) z :=
  (differentiableAt_id.sub_const _).div
    ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)) (den_ne hx hz)

lemma product_diff (m : ℕ) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (product m) z :=
  DifferentiableAt.fun_finsetProd (fun i _ => factor_diff _ (node_mem i) hz)

lemma basis_diff (m : ℕ) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (basis m) z :=
  (product_diff m hz).mul ((differentiableAt_const _).div
    ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)) (den_pos m hz))

end Hardy

end TensorOS
