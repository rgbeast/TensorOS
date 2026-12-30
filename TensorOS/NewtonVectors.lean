module

public import TensorOS.PolynomialLoss
public import TensorOS.ReflectionKernel

@[expose] public section

/-!
# Applying finite real Newton functionals to both sides of a reflection cut

The norm used is the norm of the full signed sum, retaining all
cancellations. Bounding its summands separately would lose the
uniform one-gap estimate.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset
variable {I ι κ : Type} [Fintype ι] [Fintype κ] {K : PairKernel I}

def reflected (K : PairKernel I) (p : (ι → ℕ) → I) (q : (κ → ℕ) → I)
    (t : ℝ) (j : ι ⊕ κ → ℕ) :=
  K (p (j ∘ Sum.inl)) (q (j ∘ Sum.inr)) t

def diagonal (K : PairKernel I) (p : (ι → ℕ) → I) := reflected K p p 0

def duplicate {α : Type} (m : ι → α) : ι ⊕ ι → α := Sum.elim m m

variable (h : ReflectionKernel K) (m : ι → ℕ) (n : κ → ℕ)
    (p : (ι → ℕ) → I) (q : (κ → ℕ) → I)

def vector (t : ℝ) : h.Space := ∑ j ∈ box m, multWeight m j • h.vector (p j) t

lemma vector_gram {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪vector h m p s,vector h n q t⟫_ℂ =
      multCoeff (Sum.elim m n) (reflected K p q (s+t)) := by
  rw [multCoeff_sum,vector,vector,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,multWeight_real,
    h.gram _ _ hs ht,reflected,← mul_assoc]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_comm (multWeight n k)]
  rfl

lemma vector_norm : ‖vector h m p 0‖^2 = ‖multCoeff (duplicate m) (diagonal K p)‖ := by
  have hq := vector_gram h m m p p le_rfl le_rfl (s := 0) (t := 0)
  rw [add_zero,inner_self_eq_norm_sq_to_K] at hq
  rw [duplicate,diagonal,← hq,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]

lemma vector_path : Hankel.Path (vector h m p) where
  continuous := by
    unfold vector
    exact continuousOn_finsetSum _ fun j _ => (continuousOn_const (c := multWeight m j)).smul (h.continuous_vector (p j))
  hankel s hs t ht := by
    rw [vector_gram h _ _ _ _ hs ht,
      vector_gram h _ _ _ _ le_rfl (add_nonneg hs ht),zero_add]
  growth t ht := by
    let B := ∑ j ∈ box m, ‖multWeight m j‖ * ‖h.vector (p j) 0‖
    refine ⟨B^2,0, fun k _ => ?_⟩
    rw [pow_zero,mul_one]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((h.path _).real_bound _ (by positivity)) (norm_nonneg _)

theorem reflected_bound (b : ℕ) :
    ‖coeff b (fun j => multCoeff (Sum.elim m n) (reflected K p q (sample j)))‖ ≤
      2 * (‖vector h m p 0‖ * ‖vector h n q 0‖) := by
  obtain ⟨V,hV⟩ := (vector_path h n q).extend
  let G (z : ℂ) := ⟪vector h m p 0,V (clock z)⟫_ℂ
  have hd : DifferentiableOn ℂ G disk :=
    (innerSL ℂ (vector h m p 0)).differentiable.comp_differentiableOn
      (hV.holomorphic.comp clock_diff fun _ => clock_mem)
  have hb (z : ℂ) (hz : z ∈ disk) : ‖G z‖ ≤ ‖vector h m p 0‖ * ‖vector h n q 0‖ :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hV.bounded _ (clock_mem hz)) (norm_nonneg _))
  have he (j : ℕ) : G (a j) = multCoeff (Sum.elim m n) (reflected K p q (sample j)) := by
    unfold G
    rw [clock_node,hV.real _ (sample_pos _),vector_gram h _ _ _ _ le_rfl
      (sample_pos _).le,zero_add]
  rw [← funext he]
  exact analytic_bound hd hb b

def cutValues (K : PairKernel I) (p : (ι → ℕ) → I) (q : (κ → ℕ) → I)
    (j : Option (ι ⊕ κ) → ℕ) := reflected K p q (sample (j none)) (j ∘ some)

include h in
theorem reflection_cut (l : Option (ι ⊕ κ) → ℕ) :
    ‖multCoeff l (cutValues K p q)‖^2 ≤
      4 * ‖multCoeff (duplicate (l ∘ some ∘ Sum.inl)) (diagonal K p)‖ *
      ‖multCoeff (duplicate (l ∘ some ∘ Sum.inr)) (diagonal K q)‖ := by
  have he : l ∘ some = Sum.elim (l ∘ some ∘ Sum.inl) (l ∘ some ∘ Sum.inr) :=
    funext fun x => by cases x <;> rfl
  rw [multCoeff_option,he,← vector_norm h,← vector_norm h]
  have hb := pow_le_pow_left₀ (norm_nonneg _)
    (reflected_bound h (l ∘ some ∘ Sum.inl) (l ∘ some ∘ Sum.inr) p q (l none)) 2
  rw [mul_pow,mul_pow,← mul_assoc,show (2:ℝ)^2 = 4 by norm_num] at hb
  exact hb

end Newton

end TensorOS
