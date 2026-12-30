module

public import TensorOS.ProductGrowth

@[expose] public section

/-!
# Elementary Gevrey bounds for the flat exponential cutoff

Use the exact recurrence for the derivatives of x^(-k) exp(-1/x)
with the flat extension at nonpositive x. A cubic power majorant
suffices for the quantitative arguments.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Glue
open scoped ContDiff
open Polynomial (X)

def term (k : ℕ) (x : ℝ) := x⁻¹^k * expNegInvGlue x

lemma smooth (k : ℕ) (n : ℕ) : ContDiff ℝ n (term k) := by
  unfold term
  simpa only [Polynomial.eval_pow,Polynomial.eval_X] using! expNegInvGlue.contDiff_polynomial_eval_inv_mul
    (n := (n : ℕ∞)) (X^k)

lemma deriv_eq (k : ℕ) :
    deriv (term k) = term (k+2) - (fun x => (k:ℝ) * term (k+1) x) := by
  funext x
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X^k) x).deriv
  simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.derivative_X_pow,Polynomial.eval_C] at h
  unfold term
  rw [h,Pi.sub_apply]
  cases k with
  | zero => norm_num
  | succ k => simp only [Nat.add_sub_cancel,pow_succ,Nat.cast_succ]; ring

lemma term_norm (k : ℕ) (x : ℝ) : ‖term k x‖ ≤ (k:ℝ)^k := by
  by_cases hx : x ≤ 0
  · simp only [term,expNegInvGlue.zero_of_nonpos hx,mul_zero,norm_zero]; positivity
  have ht := lt_of_not_ge hx
  have h := Real.pow_div_factorial_le_exp x⁻¹ (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h
  simp only [term,expNegInvGlue,ite_eq_right hx,Real.norm_eq_abs,
    Real.exp_neg,← div_eq_mul_inv]
  rw [abs_of_nonneg (by positivity)]
  apply le_trans _ (show (k.factorial:ℝ) ≤ (k:ℝ)^k by exact_mod_cast Nat.factorial_le_pow k)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact h

lemma derivatives (N j k : ℕ) (h : k+2*j ≤ 2*N) (x : ℝ) :
    ‖iteratedDeriv j (term k) x‖ ≤ (2*(N:ℝ)+1)^(k+3*j) := by
  let B := 2*(N:ℝ)+1
  have hk : (k:ℝ)+1 ≤ B := by
    change (k:ℝ)+1 ≤ 2*N+1
    exact_mod_cast (show k+1 ≤ 2*N+1 by omega)
  have hb : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) N]
  induction j generalizing k with
  | zero =>
    simp only [iteratedDeriv_zero,mul_zero,add_zero]
    exact (term_norm k x).trans (pow_le_pow_left₀ (by positivity)
      (show (k:ℝ) ≤ B by linarith) _)
  | succ j ih =>
    have h₁ := ih (k+2) (by omega) (by unfold B; exact_mod_cast
      (show k+2+1 ≤ 2*N+1 by omega))
    have h₂ := ih (k+1) (by omega) (by unfold B; exact_mod_cast
      (show k+1+1 ≤ 2*N+1 by omega))
    have hm : ContDiff ℝ j (fun x => (k:ℝ)*term (k+1) x) := contDiff_const.mul (smooth _ _)
    rw [iteratedDeriv_succ',deriv_eq,iteratedDeriv_sub (smooth _ _).contDiffAt hm.contDiffAt,
      iteratedDeriv_const_mul_field]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have ht : B^(k+1+3*j) ≤ B^(k+2+3*j) := pow_le_pow_right₀ hb (by omega)
    apply (add_le_add h₁ (mul_le_mul_of_nonneg_left (le_trans h₂ ht) (Nat.cast_nonneg k))).trans
    change B^(k+2+3*j) + k * B^(k+2+3*j) ≤ B^(k+3*(j+1))
    rw [show k+3*(j+1)=k+2+3*j+1 by omega,pow_succ']
    linarith [mul_le_mul_of_nonneg_right hk (pow_nonneg (zero_le_one.trans hb) (k+2+3*j))]

def complex (x : ℝ) := (expNegInvGlue x : ℂ)

lemma complex_smooth : ContDiff ℝ ∞ complex :=
  Complex.ofRealCLM.contDiff.comp expNegInvGlue.contDiff

theorem cap (N : ℕ) : Cap complex 1 ((2*(N:ℝ)+1)^3) N := by
  intro j hj x
  change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ expNegInvGlue) x‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (expNegInvGlue.contDiff (n := ⊤)).contDiffAt
    (i := j) (mod_cast le_top),norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    one_mul,← pow_mul]
  have he : term 0 = expNegInvGlue := by funext u; simp [term]
  simpa only [he,zero_add] using derivatives N j 0 (by omega) x

end Glue

end TensorOS
