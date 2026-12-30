module

public import TensorOS.WickLimit

@[expose] public section

/-!
# Factorization for independent finite Gaussian blocks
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
variable {J : Type} [Fintype J] [DecidableEq J]

lemma moment_cont : Continuous (moment (I := I)) := by
  change Continuous (fun C : I → I → ℝ => moment C)
  by_cases h : 2*(Fintype.card I/2) = Fintype.card I
  · simp only [moment,h,↓reduceIte,difference,quadratic,edgeWeight]
    fun_prop
  simp only [moment,h,↓reduceIte]
  exact continuous_const

lemma moment_congr (e : I ≃ J) (C : I → I → ℝ) (D : J → J → ℝ)
    (h : ∀ i j, C i j = D (e i) (e j)) : moment C = moment D := by
  apply tendsto_nhds_unique (stencil_limit C)
  refine (stencil_limit D).congr fun t => ?_
  unfold stencil
  rw [Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ fun m => ?_
  have hs : sign (m ∘ e) = sign m := Equiv.prod_comp e (fun i => polarity (m i))
  have hq : quadratic C (m ∘ e) = quadratic D m := by
    unfold quadratic
    refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
    simp only [edgeWeight,Function.comp_apply,h]
  rw [← hs,← hq]
  rfl

lemma empty [IsEmpty I] (C : I → I → ℝ) : moment C = 1 := by
  rw [moment_even C (k := 0) (by simp)]
  simp [difference,sign]

def block (A : I → I → ℝ) (B : J → J → ℝ) (C : I → J → ℝ) : I ⊕ J → I ⊕ J → ℝ
  | .inl i, .inl j => A i j
  | .inl i, .inr j => C i j
  | .inr j, .inl i => C i j
  | .inr i, .inr j => B i j

def cross (C : I → J → ℝ) (m : I → Bool) (l : J → Bool) :=
  ∑ i, ∑ j, bit (m i) * bit (l j) * C i j

omit [DecidableEq I] [DecidableEq J] in
lemma split_form (A : I → I → ℝ) (B : J → J → ℝ) (C : I → J → ℝ)
    (m : I → Bool) (l : J → Bool) :
    quadratic (block A B C) (Sum.elim m l) = quadratic A m + quadratic B l + cross C m l := by
  have he : (∑ j, ∑ i, bit (l j) * bit (m i) * (C i j / 2)) = cross C m l / 2 := by
    rw [cross,sum_comm]
    simp only [sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hd : (∑ i, ∑ j, bit (m i) * bit (l j) * (C i j / 2)) = cross C m l / 2 := by
    simp only [cross,sum_div,mul_div_assoc]
  simp only [quadratic,Fintype.sum_sum_type,sum_add_distrib,edgeWeight,Sum.elim_inl,
    Sum.elim_inr,block,he,hd]
  ring

def multiplier (t : ℝ) (A : I → I → ℝ) (m : I → Bool) :=
  sign m * Real.exp (t^2 * quadratic A m) / t^(Fintype.card I)

lemma block_stencil (A : I → I → ℝ) (B : J → J → ℝ) (C : I → J → ℝ) (t : ℝ) :
    stencil (block A B C) t = ∑ m, ∑ l,
      multiplier t A m * multiplier t B l * Real.exp (t^2 * cross C m l) := by
  unfold stencil
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I J Bool).symm,
    Fintype.sum_prod_type,Fintype.card_sum,pow_add]
  simp only [sum_div]
  refine sum_congr rfl fun m _ => sum_congr rfl fun l _ => ?_
  change sign (Sum.elim m l) * Real.exp (t^2 *
    quadratic (block A B C) (Sum.elim m l)) / _ = _
  rw [split_form,mul_add,mul_add,Real.exp_add,Real.exp_add]
  unfold multiplier sign
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem independent (A : I → I → ℝ) (B : J → J → ℝ) :
    moment (block A B 0) = moment A * moment B := by
  apply tendsto_nhds_unique (stencil_limit _)
  refine ((stencil_limit A).mul (stencil_limit B)).congr fun t => ?_
  rw [block_stencil]
  simp only [cross,Pi.zero_apply,mul_zero,sum_const_zero,Real.exp_zero,mul_one,
    ← mul_sum,← sum_mul,stencil,multiplier,sum_div]

end TensorOS.Gaussian
