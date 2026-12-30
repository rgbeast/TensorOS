module

public import TensorOS.MixedDifferentials

@[expose] public section

/-!
# Geometric bounds for multilinear Taylor coefficients

Adapted from TensorWightman v1.0.0, Boosts.lean (Apache-2.0).
The argument now uses iterated directional derivatives of any holomorphic
function in a proper complex normed space.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace SCV
open Metric NormalFamily
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {U : Set X} {f : X → ℂ} {x v : X} {R C : ℝ} {n : ℕ}
variable [ProperSpace X]

theorem mixed_estimate (ho : IsOpen U) (h : DifferentiableOn ℂ f U) {d : ℝ} (hd : 0 < d)
    (n : ℕ) (hu : closedBall x (n*d) ⊆ U)
    (hb : ∀ y ∈ closedBall x (n*d), ‖f y‖ ≤ C) (v : Fin n → X) :
    ‖mixed f n v x‖ ≤ C / d^n * ∏ i, ‖v i‖ := by
  induction n generalizing x with
  | zero =>
    simpa [mixed_zero] using hb x (mem_closedBall_self (by simp))
  | succ n ih =>
    have hs (y : X) (hy : y ∈ closedBall x d) :
        closedBall y (n*d) ⊆ closedBall x (↑(n+1)*d) := by
      apply closedBall_subset_closedBall'
      rw [mem_closedBall] at hy
      push_cast
      linarith
    have hu' : closedBall x d ⊆ U :=
      (closedBall_subset_closedBall (by push_cast; nlinarith [(Nat.cast_nonneg (α := ℝ) n)])).trans hu
    have hh := derivative_bound ho (mixed_diff ho h n (Fin.tail v)) hd hu'
      (fun y hy => ih ((hs y hy).trans hu) (fun p hp => hb p (hs y hy hp)) (Fin.tail v))
    rw [mixed_succ,Fin.prod_univ_succ,pow_succ]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq
    simp only [Fin.tail]
    ring

structure Control (U : Set X) (f : X → ℂ) (x : X) where
  C : ℝ
  R : ℝ
  Cpos : 0 < C
  Rpos : 0 < R
  openSet : IsOpen U
  diff : DifferentiableOn ℂ f U
  sub : closedBall x R ⊆ U
  bound : ∀ y ∈ closedBall x R, ‖f y‖ ≤ C

namespace Control
variable (b : Control U f x)

omit [ProperSpace X] in
include b in
lemma mem : x ∈ U := b.sub (mem_closedBall_self b.Rpos.le)

def M (n : ℕ) := b.C * (Real.exp 1 / b.R)^n

lemma estimate (n : ℕ) (v : Fin n → X) :
    ‖mixed f n v x‖ ≤ (n.factorial:ℝ) * b.M n * ∏ i, ‖v i‖ := by
  by_cases hn : n = 0
  · subst n
    simpa [mixed_zero,M] using! b.bound x (mem_closedBall_self b.Rpos.le)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := mixed_estimate b.openSet b.diff (div_pos b.Rpos hn') n
    (by rw [mul_div_cancel₀ _ hn'.ne']; exact b.sub)
    (by rw [mul_div_cancel₀ _ hn'.ne']; exact b.bound) v
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have e : (n:ℝ)^n ≤ (Real.exp 1)^n * n.factorial := by
    apply (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
    rw [← Real.exp_nat_mul,mul_one]
    exact Real.pow_div_factorial_le_exp _ hn'.le _
  rw [div_pow,div_div_eq_mul_div,M,div_pow]
  calc
    _ ≤ b.C * ((Real.exp 1)^n * n.factorial) / b.R^n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e b.Cpos.le)
        (pow_nonneg b.Rpos.le n)
    _ = _ := by ring

def series : FormalMultilinearSeries ℂ (X) ℂ := fun n =>
  (n.factorial:ℂ)⁻¹ • (differential b.openSet b.diff b.mem n).mkContinuous
    ((n.factorial:ℝ) * b.M n) (b.estimate n)

lemma series_apply (n : ℕ) (v : Fin n → X) :
    b.series n v = (n.factorial:ℂ)⁻¹ • mixed f n v x := rfl

lemma norm_series (n : ℕ) : ‖b.series n‖ ≤ b.M n := by
  have hM : 0 ≤ b.M n := mul_nonneg b.Cpos.le
    (pow_nonneg (div_nonneg (Real.exp_pos _).le b.Rpos.le) n)
  apply ContinuousMultilinearMap.opNorm_le_bound hM
  intro v
  rw [b.series_apply,norm_smul,norm_inv,Complex.norm_natCast]
  have hn : 0 < (n.factorial:ℝ) := by positivity
  rw [inv_mul_le_iff₀ hn,← mul_assoc]
  exact b.estimate n v

def r : ℝ≥0 := ⟨b.R / Real.exp 1, (div_pos b.Rpos (Real.exp_pos _)).le⟩
omit [ProperSpace X] in
lemma r_pos : 0 < b.r := div_pos b.Rpos (Real.exp_pos _)
omit [ProperSpace X] in
lemma r_small : 2 * (b.r:ℝ) ≤ b.R := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  change 2 * (b.R / Real.exp 1) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_left h b.Rpos.le

lemma radius : (b.r:ENNReal) ≤ b.series.radius := by
  apply b.series.le_radius_of_bound b.C
  intro n
  apply (mul_le_mul_of_nonneg_right (b.norm_series n) (pow_nonneg b.r.2 n)).trans
  rw [M,mul_assoc,← mul_pow]
  have he : Real.exp 1 / b.R * b.r = 1 := by
    change Real.exp 1 / b.R * (b.R / Real.exp 1) = _
    rw [div_mul_div_cancel₀ b.Rpos.ne',div_self (Real.exp_pos _).ne']
  change b.C * (Real.exp 1 / b.R * (b.r:ℝ)) ^ n ≤ b.C
  rw [he,one_pow,mul_one]

end Control

end SCV

end TensorOS
