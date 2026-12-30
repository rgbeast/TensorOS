module

public import TensorOS.Poisson

@[expose] public section

/-!
# Cancellation on imaginary translates of a Hankel kernel

An absolute bound on individual power series terms would grow with the
imaginary part. Instead, combine the two indices at fixed total degree
inside the Hilbert inner product. The entire vector average is then a
contraction throughout the closed right half-plane.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Poisson
open Finset

lemma diagonal_sum {f : ℕ × ℕ → ℂ} (hf : Summable f) :
    (∑' i, ∑' j, f (i,j)) = ∑' n : ℕ, ∑ p ∈ antidiagonal n, f p := by
  let e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  rw [← hf.tsum_prod, ← e.tsum_eq f]
  have h : Summable (fun q => f (e q)) := e.summable_iff.mpr hf
  rw [h.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  refine tsum_congr fun n => ?_
  conv_rhs => rw [← sum_finset_coe]
  rw [tsum_fintype]
  rfl

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a b : ℕ → H} {C D : ℝ}

lemma left_avg (ha : ∀ k, ‖a k‖ ≤ C) (z : ℂ) (v : H) :
    ⟪avg a z,v⟫_ℂ = ∑' i, ⟪weight z i • a i,v⟫_ℂ :=
  ((innerSL ℂ).flip v).map_tsum (summable ha z)

lemma right_avg (hb : ∀ k, ‖b k‖ ≤ D) (w : ℂ) (u : H) :
    ⟪u,avg b w⟫_ℂ = ∑' j, ⟪u,weight w j • b j⟫_ℂ :=
  (innerSL ℂ u).map_tsum (summable hb w)

lemma avg_inner (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ D)
    (he : ∀ i j, ⟪a i,b j⟫_ℂ = ⟪a 0,b (i+j)⟫_ℂ) (z w : ℂ) :
    ⟪avg a z,avg b w⟫_ℂ = ⟪a 0,avg b (conj z+w)⟫_ℂ := by
  let f := fun p : ℕ × ℕ => ⟪weight z p.1 • a p.1, weight w p.2 • b p.2⟫_ℂ
  have hs : Summable f := Summable.of_norm_bounded
    ((norm_summable ha z).mul_of_nonneg (norm_summable hb w)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) (fun _ => norm_inner_le_norm _ _)
  rw [left_avg ha, right_avg hb (conj z+w)]
  simp_rw [right_avg hb w]
  refine (diagonal_sum hs).trans ?_
  refine tsum_congr fun n => ?_
  rw [inner_smul_right, ← convolution, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  dsimp only [f]
  rw [inner_smul_left, inner_smul_right, he, weight_conj, mem_antidiagonal.mp hp, mul_assoc]

lemma norm_avg (ha : ∀ k, ‖a k‖ ≤ ‖a 0‖)
    (he : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪a 0,a (i+j)⟫_ℂ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖avg a z‖ ≤ ‖a 0‖ := by
  have e := avg_inner ha ha he z z
  rw [add_comm (conj z), Complex.add_conj] at e
  have h := norm_inner_le_norm (𝕜 := ℂ) (a 0) (avg a ((2*z.re : ℝ) : ℂ))
  rw [← e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
    (norm_nonneg _)] at h
  have k := norm_avg_real ha (show 0 ≤ 2*z.re by positivity)
  nlinarith [mul_le_mul_of_nonneg_left k (norm_nonneg (a 0)), norm_nonneg (a 0)]

end Poisson

end TensorOS
