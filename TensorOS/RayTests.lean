module

public import TensorOS.StandardRay

@[expose] public section

/-!
# Uniform bounds on iterated ray derivatives of a Schwartz test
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
open MeasureTheory JointVacuum Forward
open TimeSections (up)
open Chronos
namespace Rates
variable {n w N q k : ℕ} {D s : ℝ}
open LineDeriv

lemma along_eq (y : Events n) : along y = (∂_{-y} : Test n → Test n) := by
  funext f
  apply (transport n).injective
  rw [along,ContinuousLinearEquiv.apply_symm_apply,rate,LineDeriv.lineDerivOpCLM_apply]
  change _ = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (chart n) (∂_{-y} f)
  have he := SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℂ
    (-(chart n).symm y) (chart n) f
  rw [map_neg,ContinuousLinearEquiv.apply_symm_apply] at he
  exact he

lemma along_norm (k : ℕ) (f : Test n) (x : Events n) :
    ‖((along (axis n))^[k] f) x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ * (2^n:ℝ)^k := by
  rw [along_eq,← iteratedLineDerivOp_const_eq_iter_lineDerivOp,
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  apply ((iteratedFDeriv ℝ k (⇑f) x).le_opNorm (fun _ => -axis n)).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_neg]
  have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((axis_bound n).trans hn) k)
    (norm_nonneg _)

lemma test_bound (hk : k ≤ n*w) (hm : N ≤ n*w) (f : Test n) (x : Events n) :
    (1+‖x‖)^N * ‖((along (axis n))^[k] f) x‖ ≤
      2^(n*w) * aritySeminorm n w f * (2^n:ℝ)^(n*w) := by
  apply (mul_le_mul_of_nonneg_left (along_norm k f x) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (n*w,n*w)) hm hk f x)
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk) (by positivity) (by positivity)

/-- A product majorant with a known integral on time-first event tuples. -/
def weightL1 (x : Events n) := Local.major (flat n x)

lemma weightL1_integrable (n : ℕ) : Integrable (@weightL1 n) :=
  (Local.flat_volume n).integrable_comp_of_integrable (Local.major_integrable n)

lemma weightL1_integral (n : ℕ) : (∫ x : Events n, weightL1 x) = (π^4)^n :=
  ((Local.flat_volume n).integral_comp (flat n).toHomeomorph.measurableEmbedding _).trans
    (Local.major_integral n)

lemma weightL1_bound {x : Events n} {z : ℂ} {B : ℝ}
    (h : ‖z‖ * (1+‖x‖)^(8*n) ≤ B) : ‖z‖ ≤ B * weightL1 x := by
  rw [weightL1,Local.major,Finset.prod_inv_distrib,← div_eq_mul_inv,le_div_iff₀
    (Finset.prod_pos fun _ _ => by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h
  calc
    _ ≤ ∏ _ : Fin n × Fin 4, (1+‖x‖)^2 := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      have hv : |(flat n x) i| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (x i.1) i.2).trans (norm_le_pi_norm x i.1)
      have he := pow_le_pow_left₀ (abs_nonneg _) hv 2
      rw [sq_abs] at he
      nlinarith [norm_nonneg x]
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_fin,← pow_mul,show 2*(n*4) = 8*n by omega]

end Rates

end TensorOS
