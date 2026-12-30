module

public import TensorOS.HalfPlane
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section

/-!
# A uniform lower bound for a monic polynomial on the interpolation interval

The last forward difference of a monic polynomial at the integers is
its factorial. This gives an elementary exponential lower bound after
rescaling to the fixed interval [0,1/8].
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Hardy
open Finset Metric
variable {m n k j : ℕ} {x y R : ℝ} {z : ℂ}
open Polynomial

lemma monic_difference (P : ℝ[X]) (hp : P.Monic) (hn : P.natDegree = n)
    (hb : ∀ j : ℕ, j ≤ n → |P.eval (j:ℝ)| ≤ R) : (n.factorial : ℝ) ≤ 2^n * R := by
  have he := congrFun P.fwdDiff_iter_degree_eq_factorial (0:ℝ)
  rw [hn,fwdDiff_iter_eq_sum_shift,hp.leadingCoeff,one_smul] at he
  have he' : (n.factorial : ℝ) = ∑ j ∈ range (n+1),
      ((-1:ℤ)^(n-j) * (n.choose j:ℤ)) • P.eval (j:ℝ) := by
    simpa using! he.symm
  calc
    _ = ‖∑ j ∈ range (n+1), ((-1:ℤ)^(n-j) * (n.choose j:ℤ)) • P.eval (j:ℝ)‖ := by
      rw [← he',Real.norm_of_nonneg (by positivity)]
    _ ≤ ∑ j ∈ range (n+1), (n.choose j:ℝ) * R := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun j hj => ?_
      rw [norm_zsmul ℝ]
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
        norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_natCast]
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb j (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
    _ = _ := by rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose];norm_num

def interval := Set.Icc (0:ℝ) (1/8)

theorem monic_lower (a : ℕ → ℝ) (n : ℕ)
    (hb : ∀ x ∈ interval, (∏ j ∈ range n, |x - a j|) ≤ R) :
    1 ≤ (16 * Real.exp 1)^n * R := by
  by_cases hn : n = 0
  · subst n
    simpa using hb 0 ⟨le_rfl,by norm_num⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let b := 8*(n:ℝ)
  have hp : 0 < b := by unfold b; positivity
  let P : ℝ[X] := ∏ j ∈ range n, (X - C (b*a j))
  have hm : P.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hd : P.natDegree = n := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,mul_one]
  have ht : (n.factorial:ℝ) ≤ 2^n * (b^n*R) := by
    refine monic_difference P hm hd fun j hj => ?_
    have hu : (j:ℝ) / b ∈ interval := by
      refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
      unfold b
      linarith [show (j:ℝ) ≤ n by exact_mod_cast hj]
    have hv := mul_le_mul_of_nonneg_left (hb _ hu) (pow_nonneg hp.le n)
    apply le_trans _ hv
    have he (k : ℕ) : (j:ℝ) - b*a k = b*((j:ℝ)/b-a k) := by field_simp
    simp only [P,eval_prod,eval_sub,eval_X,eval_C,he,Finset.abs_prod,abs_mul,abs_of_pos (pow_pos hp n),
      prod_mul_distrib,prod_const,card_range]
    exact le_rfl
  have hr : 0 ≤ R := (prod_nonneg fun _ _ => abs_nonneg _).trans (hb 0 ⟨le_rfl,by norm_num⟩)
  have hs : (n:ℝ)^n ≤ Real.exp 1 ^ n * (n.factorial:ℝ) := by
    rw [← Real.exp_nat_mul,mul_one,← div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))]
    exact Real.pow_div_factorial_le_exp n hn'.le _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n.factorial:ℝ))
  rw [mul_one]
  apply ht.trans
  calc
    _ = 16^n * R * (n:ℝ)^n := by unfold b;rw [show (16:ℝ) = 2*8 by norm_num,mul_pow,mul_pow 2];ring
    _ ≤ 16^n * R * (Real.exp 1^n * (n.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [mul_pow];ring

end Hardy

end TensorOS
