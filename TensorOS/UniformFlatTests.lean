module

public import TensorOS.FlatDecay
public import TensorOS.RayTests

@[expose] public section

/-!
# Arity costs for integration on the flat test space

These estimates depend on the real density bound, with no use of
reflection positivity or holomorphy.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS

open MeasureTheory
namespace Separated
variable {n N k s : ℕ} {C : ℝ} {F : Events n → ℂ}

lemma component_le (f : Test n) {j l : ℕ} (hj : j ≤ n*s) (hl : l ≤ n*s) :
    SchwartzMap.seminorm ℂ j l f ≤ aritySeminorm n s f := by
  apply SchwartzMap.seminorm_le_bound ℂ j l f (apply_nonneg _ _)
  intro x
  apply (SchwartzMap.le_seminorm ℝ j l f x).trans
  exact Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ (Events n) ℂ)
    (x := f) (Finset.mem_Iic.mpr (show (j,l) ≤ (n*s,n*s) from ⟨hj,hl⟩))

lemma jet_cost (f : Test n) (hj : 2*N ≤ n*s) :
    Carriers.bound f 0 (2*N) ≤ 2^(n*s) * aritySeminorm n s f := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (2*N+1), aritySeminorm n s f := by
      refine Finset.sum_le_sum fun i hi => component_le f (Nat.zero_le _) ?_
      exact (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (apply_nonneg _ _)
      have hh : 2*N+1 ≤ 2^(n*s) :=
        (show 2*N+1 ≤ 2^(2*N) from Nat.lt_two_pow_self).trans
          (Nat.pow_le_pow_right (by decide) hj)
      exact_mod_cast hh

/-- The two estimates used in the Taylor and decay argument cost at
most a geometric factor for an order linear in the arity. -/
lemma uniform_cost (f : Test n) (h : 2*(k+N) ≤ n*s) :
    cost N k f ≤ 2 * (2^s)^n * aritySeminorm n s f := by
  have ht : ((Finset.Iic (2*(k+N),0)).sup
      (schwartzSeminormFamily ℂ (Events n) ℂ)) f ≤ aritySeminorm n s f := by
    apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
    intro a ha
    obtain ⟨ha,hb⟩ := Finset.mem_Iic.mp ha
    exact component_le f (ha.trans h) (hb.trans (Nat.zero_le _))
  have hk := jet_cost f (N := N) (s := s) (by omega)
  have hw : (2:ℝ)^(2*(k+N)) ≤ 2^(n*s) := pow_le_pow_right₀ (by norm_num) h
  apply (add_le_add hk (mul_le_mul hw ht (apply_nonneg _ _) (by positivity))).trans_eq
  rw [← pow_mul, Nat.mul_comm s]
  ring

lemma Estimate.integral (h : Estimate F C N) (hc : 0 ≤ C) (f : ZeroTest n) :
    ‖∫ x, F x * f.val x‖ ≤ C * cost N (8*n) f.val * (π^4)^n := by
  have hw (x : Events n) : ‖F x * f.val x‖ ≤ C * cost N (8*n) f.val * Rates.weightL1 x := by
    apply Rates.weightL1_bound
    have ht := h.majorant hc (8*n) f x
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_inv_mul] at ht
    exact (le_div_iff₀ (by positivity)).mp ht
  apply (norm_integral_le_of_norm_le ((Rates.weightL1_integrable n).const_mul
    (C * cost N (8*n) f.val)) (ae_of_all _ hw)).trans_eq
  rw [integral_const_mul,Rates.weightL1_integral]

end Separated

end TensorOS
