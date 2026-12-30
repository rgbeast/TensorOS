module

public import TensorOS.MomentKernels

@[expose] public section

/-!
# Finite differences of a Gaussian generating function

The function on a finite index set is represented by an array of
pair coefficients. We keep the factor 1/2 in its quadratic form.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Gaussian

open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else 0

def polarity (b : Bool) : ℝ := if b then 1 else -1

def sign (m : I → Bool) : ℝ := ∏ i, polarity (m i)

omit [DecidableEq I] in
lemma abs_sign (m : I → Bool) : |sign m| = 1 := by
  unfold sign
  rw [Finset.abs_prod]
  exact prod_eq_one fun i _ => by cases m i <;> simp [polarity]

def toggle (i : I) : Equiv.Perm (I → Bool) :=
  Function.Involutive.toPerm (fun m => update m i (!(m i))) (by
    intro m
    simp)

omit [Fintype I] in
lemma toggle_ne (i : I) (m : I → Bool) {j : I} (h : j ≠ i) : toggle i m j = m j :=
  update_of_ne h _ _

lemma sign_toggle (i : I) (m : I → Bool) : sign (toggle i m) = -sign m := by
  have h : polarity (toggle i m i) = -polarity (m i) := by
    change polarity (update m i (!(m i)) i) = _
    rw [update_self]
    cases m i <;> simp [polarity]
  have he : (∏ j ∈ univ.erase i, polarity (toggle i m j)) =
      ∏ j ∈ univ.erase i, polarity (m j) :=
    prod_congr rfl fun j hj => congrArg polarity (toggle_ne i m (mem_erase.mp hj).1)
  unfold sign
  rw [← mul_prod_erase _ _ (mem_univ i),he,h,neg_mul,mul_prod_erase _ (fun j => polarity (m j)) (mem_univ i)]

abbrev Edges (k : ℕ) (I : Type) := (Fin k × Bool) → I

def edgeWeight (C : I → I → ℝ) (m : I → Bool) (u v : I) :=
  bit (m u) * bit (m v) * (C u v / 2)

def quadratic (C : I → I → ℝ) (m : I → Bool) :=
  ∑ i, ∑ j, edgeWeight C m i j

def monomial (C : I → I → ℝ) (m : I → Bool) (b : Edges k I) : ℝ :=
  ∏ j, edgeWeight C m (b (j,false)) (b (j,true))

def pairs (k : ℕ) (I : Type) : Edges k I ≃ (Fin k → I × I) where
  toFun b j := (b (j,false),b (j,true))
  invFun a j := if j.2 then (a j.1).2 else (a j.1).1
  left_inv b := by funext j; rcases j with ⟨j,b⟩; cases b <;> rfl
  right_inv _ := rfl

omit [DecidableEq I] in
lemma expand (C : I → I → ℝ) (m : I → Bool) (k : ℕ) :
    (quadratic C m)^k = ∑ b : Edges k I, monomial C m b := by
  have he : quadratic C m = ∑ u : I × I, edgeWeight C m u.1 u.2 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [show (quadratic C m)^k = ∏ _ : Fin k, quadratic C m by simp,he,Fintype.prod_sum]
  exact (Equiv.sum_comp (pairs k I) (fun a => ∏ j, edgeWeight C m (a j).1 (a j).2)).symm

/-- Any repeated or missing index of a term of low enough order
prevents it from contributing to the mixed finite difference. -/
lemma cancel (C : I → I → ℝ) (b : Edges k I) (hb : ¬ Surjective b) :
    (∑ m : I → Bool, sign m * monomial C m b) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hb
  have hn (j : Fin k × Bool) : b j ≠ i := fun e => hi ⟨j,e⟩
  have he (m : I → Bool) : monomial C (toggle i m) b = monomial C m b := by
    unfold monomial edgeWeight
    simp only [toggle_ne i m (hn _)]
  let F := fun m => sign m * monomial C m b
  have h : (∑ m, F m) = -(∑ m, F m) := by
    refine (Equiv.sum_comp (toggle i) F).symm.trans ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [F,sign_toggle,he,neg_mul]
  change (∑ m, F m) = 0
  linarith

lemma covered (C : I → I → ℝ) (b : Edges k I) (hb : Surjective b) :
    (∑ m : I → Bool, sign m * monomial C m b) =
      ∏ j, C (b (j,false)) (b (j,true)) / 2 := by
  rw [sum_eq_single (fun _ => true)]
  · simp [sign,polarity,monomial,edgeWeight,bit]
  · intro m _ hm
    have h : ∃ i, m i ≠ true := by
      by_contra! h
      exact hm (funext h)
    obtain ⟨i,hi⟩ := h
    obtain ⟨⟨j,u⟩,rfl⟩ := hb i
    unfold monomial
    rw [prod_eq_zero (mem_univ j),mul_zero]
    cases u <;> simp [edgeWeight,bit,hi]
  simp

end TensorOS.Gaussian
