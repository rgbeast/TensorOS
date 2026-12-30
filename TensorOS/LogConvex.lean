module

public import TensorWightman.NormalFamily

@[expose] public section

/-!
# A polynomial bound rules out growth of a reflection norm

Only integer multiples of each positive time need to be controlled.
The argument allows null states. It uses no quotient operator, no
differentiability, and no uniformity in the time step.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Hankel

def Polynomial (f : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 0 < n → f n ≤ C * (n:ℝ)^d

theorem logconvex_bound {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hl : ∀ n, f (n+1)^2 ≤ f n * f (n+2)) (hp : Polynomial f) :
    f 1 ≤ f 0 := by
  by_contra! h
  have h1 := (hf _).trans_lt h
  have h0 : 0 < f 0 := by
    by_contra! h'
    have he := le_antisymm h' (hf 0)
    have ht := hl 0
    rw [he,zero_mul] at ht
    exact (sq_pos_of_pos h1).not_ge ht
  let r := f 1 / f 0
  have hr : 1 < r := (one_lt_div h0).mpr h
  have hr' := zero_lt_one.trans hr
  have grow (n : ℕ) : 0 < f n ∧ r * f n ≤ f (n+1) := by
    induction n with
    | zero => exact ⟨h0,(div_mul_cancel₀ (f 1) h0.ne').le⟩
    | succ n ih =>
      refine ⟨(mul_pos hr' ih.1).trans_le ih.2, ?_⟩
      apply le_of_mul_le_mul_left _ ih.1
      calc
        _ = (r * f n) * f (n+1) := by ring
        _ ≤ f (n+1) * f (n+1) := mul_le_mul_of_nonneg_right ih.2 (hf _)
        _ ≤ f n * f (n+2) := by rw [← sq]; exact hl n
  have low (n : ℕ) : f 0 * r^n ≤ f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_left_comm]
      exact (mul_le_mul_of_nonneg_left ih hr'.le).trans (grow n).2
  obtain ⟨C,d,hC⟩ := hp
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul C
  rw [mul_zero] at ht
  apply h0.not_ge
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hr' n)]
  exact (low n).trans (hC n hn)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Symmetric (v : ℝ → H) : Prop :=
  ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → ⟪v s,v t⟫_ℂ = ⟪v 0,v (s+t)⟫_ℂ

def Growth (v : ℝ → H) : Prop :=
  ∀ t, 0 < t → Polynomial (fun n => ‖v (n*t)‖^2)

lemma symmetric_convex {v : ℝ → H} (h : Symmetric v) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (‖v (((n+1 : ℕ):ℝ)*t)‖^2)^2 ≤ ‖v (n*t)‖^2 * ‖v (((n+2 : ℕ):ℝ)*t)‖^2 := by
  have e : ⟪v (((n+1 : ℕ):ℝ)*t),v (((n+1 : ℕ):ℝ)*t)⟫_ℂ =
      ⟪v (n*t),v (((n+2 : ℕ):ℝ)*t)⟫_ℂ := by
    rw [h _ (by positivity) _ (by positivity), h (n*t) (by positivity) _ (by positivity)]
    push_cast
    ring_nf
  have k := norm_inner_le_norm (𝕜 := ℂ) (v (n*t)) (v (((n+2 : ℕ):ℝ)*t))
  rw [← e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
    (norm_nonneg _)] at k
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) k 2

theorem contraction {v : ℝ → H} (h : Symmetric v) (hp : Growth v)
    (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ ‖v 0‖ := by
  rcases ht.eq_or_lt with h0 | hpos
  · rw [h0]
  have k := logconvex_bound (f := fun n => ‖v (n*t)‖^2) (fun n => sq_nonneg _)
    (symmetric_convex h ht) (hp t hpos)
  simp only [Nat.cast_zero, Nat.cast_one, one_mul, zero_mul] at k
  exact le_of_sq_le_sq k (norm_nonneg _)

end Hankel

end TensorOS
