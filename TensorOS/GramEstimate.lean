module

public import TensorOS.GramMonomials

@[expose] public section

/-!
# Joint Taylor estimates control arbitrary finite combinations of vectors
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Real NNReal ENNReal InnerProductSpace

namespace TensorOS.Gram

variable {ι J : Type} [Fintype ι] {n : ℕ}

def block (s : Finset J) (c : J → ℝ) (x : J → V ι) (p : Form ι n) (d : ℝ) :=
  ∑ j ∈ s, ∑ k ∈ s, c j * c k * p (fun _ => (d • x j,d • x k))

def weight (s : Finset J) (c : J → ℝ) (x : J → V ι) (a : Fin n → Option ι) :=
  ∑ j ∈ s, c j * monomial a (x j)

lemma block_eq (s : Finset J) (c : J → ℝ) (x : J → V ι) (p : Form ι n) (d : ℝ) :
    block s c x p d = ∑ a : Fin n → Side ι,
      weight s c x (left ∘ a) * weight s c x (right ∘ a) * cell p d a := by
  simp only [block,expand,Finset.mul_sum]
  have hr (j : J) := Finset.sum_comm (s := s)
    (t := (Finset.univ : Finset (Fin n → Side ι)))
    (f := fun k a => c j * c k *
      (monomial (left ∘ a) (x j) * monomial (right ∘ a) (x k) * cell p d a))
  simp only [hr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [weight,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma block_le (s : Finset J) (c : J → ℝ) {x : J → V ι} (hx : ∀ j, x j ∈ Region ι)
    (p : Form ι n) {d R : ℝ} (hd : 0 ≤ d) (hr : Fintype.card (Side ι) * d ≤ R) :
    block s c x p d ≤ ‖p‖ * R^n * ‖∑ j ∈ s, c j • feature (x j)‖^2 := by
  let W := ‖∑ j ∈ s, c j • feature (x j)‖
  rw [block_eq]
  have h (a : Fin n → Side ι) :
      weight s c x (left ∘ a) * weight s c x (right ∘ a) * cell p d a ≤
        W^2 * (‖p‖ * d^n) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,norm_mul,norm_mul,sq]
    exact mul_le_mul
      (mul_le_mul (moment_le _ s c hx) (moment_le _ s c hx) (norm_nonneg _) (norm_nonneg _))
      (cell_le p hd a) (norm_nonneg _) (mul_self_nonneg _)
  refine (Finset.sum_le_sum (fun a _ => h a)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow]
  calc
    _ = ‖p‖ * ((Fintype.card (Side ι) : ℝ) * d)^n * W^2 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr n) (norm_nonneg _))
      (sq_nonneg _)

end TensorOS.Gram
