module

public import TensorOS.HardyContour

@[expose] public section

/-!
# Rational Newton interpolation on the unit disk

The same basis is used for the qualitative and quantitative arguments.
The sharper, linear exponent in the coefficient estimate permits a fixed
number of reflection steps on each compact subdisk.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset Metric
export Hardy (node a weight coeff basis weight_real weight_zero coeff_eq inverse analytic_bound decay)

lemma a_mem (k : ℕ) : a k ∈ ball (0:ℂ) 1 :=
  mem_ball_zero_iff.mpr ((Hardy.norm_a k).trans_lt (by norm_num))

lemma basis_vanish {j m : ℕ} (h : j < m) : basis m (a j) = 0 := Hardy.basis_zero h

lemma basis_diff (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (basis m) z := by
  unfold basis Hardy.product Hardy.adjust
  refine DifferentiableAt.mul (DifferentiableAt.fun_finsetProd fun i _ => ?_) ?_
  · unfold Hardy.factor
    exact (differentiableAt_id.sub_const _).div
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)) (Hardy.den_pos i hz)
  · exact (differentiableAt_const _).div
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)) (Hardy.den_pos m hz)

lemma upper {z : ℂ} {ρ : ℝ} (hr : ρ < 1) (hz : decay ‖z‖ ≤ ρ) (m : ℕ) :
    ‖basis m z‖ ≤ 2*ρ^m := by
  have hh : ‖z‖ < 1 := by unfold decay at hz; linarith
  refine (Hardy.basis_bound le_rfl hh m).trans ?_
  have : 0 < decay ‖z‖ := (Hardy.decay_mem (norm_nonneg _) hh).1
  gcongr

lemma two_pow (m : ℕ) : (2:ℝ)^m ≤ Real.exp m := by
  have ht : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [mul_one] using!
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ht m).trans_eq (Real.exp_nat_mul 1 m).symm

theorem linear_weight {m M : ℕ} (hm : m ≤ M) :
    ∑ j ∈ range (m+1), ‖weight m j‖ ≤ Real.exp (8*(M:ℝ)) := by
  have ha : 96 ≤ Real.exp 7 := by
    exact le_trans (by norm_num : (96:ℝ) ≤ 2^7) (by simpa using two_pow 7)
  have hb : 96 * Real.exp 1 ≤ Real.exp 8 := by
    rw [show (8:ℝ) = 7+1 by norm_num,Real.exp_add]
    gcongr
  apply (Hardy.total_weight m).trans
  apply (pow_le_pow_left₀ (by positivity) hb m).trans
  rw [← Real.exp_nat_mul, mul_comm]
  gcongr

end Newton

end TensorOS
