module

public import TensorWightman.NormalFamily
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# Entire Poisson averages with values in a Banach space

The vector at index k will be a packet translated by k/N. For now
we only use a uniform norm bound on the sequence.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Poisson
open Finset Metric

def weight (z : ℂ) (k : ℕ) := Complex.exp (-z) * (z ^ k / k.factorial)
def mass (x : ℝ) (k : ℕ) := Real.exp (-x) * (x ^ k / k.factorial)

lemma mass_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ mass x k := by
  unfold mass
  positivity

lemma weight_real (x : ℝ) (k : ℕ) : weight x k = (mass x k : ℂ) := by
  simp [weight, mass, Complex.ofReal_exp]

lemma weight_conj (z : ℂ) (k : ℕ) : conj (weight z k) = weight (conj z) k := by
  simp [weight, ← Complex.exp_conj]

lemma mass_total (x : ℝ) : HasSum (mass x) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

lemma weight_norm (z : ℂ) (k : ℕ) :
    ‖weight z k‖ = Real.exp (-z.re) * (‖z‖ ^ k / k.factorial) := by
  simp [weight, Complex.norm_exp]

lemma weight_norm_summable (z : ℂ) : Summable (fun k => ‖weight z k‖) := by
  simp_rw [weight_norm]
  exact (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable.mul_left _

lemma convolution (z w : ℂ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, weight z p.1 * weight w p.2) = weight (z+w) n := by
  unfold weight
  rw [neg_add, Complex.exp_add, (Commute.all z w).add_pow', sum_div, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, ← mem_antidiagonal.mp hp,
    Nat.cast_add_choose, mem_antidiagonal.mp hp]
  field_simp [Nat.factorial_ne_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a : ℕ → E} {C : ℝ}

def avg (a : ℕ → E) (z : ℂ) := ∑' k, weight z k • a k

lemma norm_summable (ha : ∀ k, ‖a k‖ ≤ C) (z : ℂ) :
    Summable (fun k => ‖weight z k • a k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((weight_norm_summable z).mul_right C)
  intro k
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (ha k) (norm_nonneg _)

lemma norm_avg_real (ha : ∀ k, ‖a k‖ ≤ C) {x : ℝ} (hx : 0 ≤ x) : ‖avg a x‖ ≤ C := by
  refine (norm_tsum_le_tsum_norm (norm_summable ha x)).trans ?_
  have h := (mass_total x).mul_right C
  rw [one_mul] at h
  refine (norm_summable ha x).tsum_le_tsum ?_ h.summable |>.trans_eq h.tsum_eq
  intro k
  rw [norm_smul, weight_real, Complex.norm_real, Real.norm_of_nonneg (mass_nonneg hx k)]
  exact mul_le_mul_of_nonneg_left (ha k) (mass_nonneg hx k)

variable [CompleteSpace E]

lemma summable (ha : ∀ k, ‖a k‖ ≤ C) (z : ℂ) : Summable (fun k => weight z k • a k) :=
  (norm_summable ha z).of_norm

lemma differentiable (ha : ∀ k, ‖a k‖ ≤ C) : Differentiable ℂ (avg a) := by
  intro z
  let R := ‖z‖ + 1
  have hz : z ∈ ball (0:ℂ) R := by simp [R]
  have hs := ((NormedSpace.expSeries_div_hasSum_exp R).summable.mul_left (Real.exp R)).mul_right C
  refine DifferentiableOn.differentiableAt
    (Complex.differentiableOn_tsum_of_summable_norm (F := fun k w => weight w k • a k)
      hs (fun k => by unfold weight; fun_prop) isOpen_ball ?_) (isOpen_ball.mem_nhds hz)
  intro k w hw
  have hc := (norm_nonneg _).trans (ha k)
  have hr : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
  have he : -w.re ≤ R := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hr)
  rw [norm_smul, weight_norm]
  gcongr
  exact ha k

end Poisson

end TensorOS
