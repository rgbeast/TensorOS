module

public import TensorOS.TimeProducts

@[expose] public section

/-!
# Finite-order bounds for products of compact probes

A total derivative of order j costs the j-th power of the sum of
the single-site rates. Multiplying worst case j-th derivatives over
all sites would give a much larger estimate.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
open scoped ContDiff
open Finset

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Cap (f : X → ℂ) (B L : ℝ) (N : ℕ) :=
  ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B * L^j

namespace Cap
variable {f g : X → ℂ} {B C L R : ℝ} {N : ℕ}

lemma mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Cap f B L N) (k : Cap g C R N) : Cap (fun x => f x * g x) (B*C) (L+R) N := by
  intro j hj x
  apply (norm_iteratedFDeriv_mul_le hf hg x (n := j) (mod_cast le_top)).trans
  rw [add_pow,mul_sum]
  apply sum_le_sum
  intro i hi
  have h₁ := h i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj) x
  have h₂ := k (j-i) ((Nat.sub_le _ _).trans hj) x
  have h₃ := mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  apply (le_of_eq (mul_assoc _ _ _)).trans
  exact (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)).trans_eq (by ring)

lemma one : Cap (fun _ : X => (1:ℂ)) 1 0 N := by
  intro j _ x
  cases j with
  | zero => simp
  | succ j => simp [iteratedFDeriv_succ_const]

lemma prod {ι : Type} {u : ι → X → ℂ} (s : Finset ι)
    (hs : ∀ i, ContDiff ℝ ∞ (u i)) (h : ∀ i, Cap (u i) B L N) :
    Cap (fun x => ∏ i ∈ s, u i x) (B^s.card) (s.card*L) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (X := X) (N := N))
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm (_ * L)]
    simp only [prod_insert hi]
    exact mul (hs i) (contDiff_prod (f := u) fun j _ => hs j) (h i) ih

lemma sub (h : Cap f B L N) (a : X) : Cap (fun x => f (x-a)) B L N := by
  intro j hj x
  rw [iteratedFDeriv_comp_sub]
  exact h j hj _

lemma comp (h : Cap f B L N) (hf : ContDiff ℝ ∞ f) (a : Y →L[ℝ] X)
    {D : ℝ} (ha : ‖a‖ ≤ D) : Cap (f ∘ a) B (L*D) N := by
  intro j hj x
  rw [a.iteratedFDeriv_comp_right hf _ (mod_cast le_top)]
  apply ((iteratedFDeriv ℝ j f (a x)).norm_compContinuousLinearMap_le (fun _ => a)).trans
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow,← mul_assoc]
  exact mul_le_mul (h _ hj _) (pow_le_pow_left₀ (norm_nonneg _) ha _) (by positivity)
    ((norm_nonneg _).trans (h _ hj (a x)))

lemma contract (h : Cap f B L N) (hf : ContDiff ℝ ∞ f) (a : Y →L[ℝ] X)
    (ha : ∀ y, ‖a y‖ ≤ ‖y‖) : Cap (f ∘ a) B L N := by
  have ht : ‖a‖ ≤ 1 := a.opNorm_le_bound zero_le_one fun y => by simpa using ha y
  simpa only [mul_one] using h.comp hf a ht

lemma conjugate (h : Cap f B L N) : Cap (fun x => conj (f x)) B L N := by
  intro j hj x
  change ‖iteratedFDeriv ℝ j (Complex.conjLIE ∘ f) x‖ ≤ _
  rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
  exact h _ hj _

end Cap

/-- A convenient power-majorant convention for compact Gevrey tests. -/
def Gevrey (f : X → ℂ) (R : ℝ) (p : ℕ) :=
  ∀ N : ℕ, Cap f R (R*((N:ℝ)+1)^p) N

end TensorOS
