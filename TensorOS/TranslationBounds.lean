module

public import TensorOS.EuclideanTests
public import TensorWightman.Convolution
public import Mathlib.Analysis.LocallyConvex.HahnBanach

@[expose] public section

/-!
# Translation bounds on the zero-diagonal space

A continuous seminorm on the ambient Schwartz space dominates the
functional on its subspace. We only use this inequality. No Schwinger
distribution is defined on a general test with nonzero diagonal jets.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS
open JointVacuum (translateTest)
variable {n : ℕ}

lemma test_translate (a : Events n) (f : Test n) :
    translateTest a f = (transport n).symm
      (translateTest ((chart n).symm a) (transport n f)) := by
  apply SchwartzMap.ext
  intro x
  change f (x-a) = f (chart n ((chart n).symm x - (chart n).symm a))
  rw [map_sub (chart n), (chart n).apply_symm_apply, (chart n).apply_symm_apply]

lemma test_translate_continuous (f : Test n) : Continuous (fun a => translateTest a f) := by
  simp_rw [test_translate]
  exact (transport n).symm.continuous.comp
    ((JointVacuum.translate_continuous (transport n f)).comp (chart n).symm.continuous)

section General
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma translate_seminorm (f : SchwartzMap X ℂ) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : X,
      SchwartzMap.seminorm ℂ k j (translateTest a f) ≤ C * (1+‖a‖)^k := by
  let p : Seminorm ℂ (SchwartzMap X ℂ) := (Finset.Iic (k,j)).sup (fun i => SchwartzMap.seminorm ℂ i.1 i.2)
  have hp : 0 ≤ p f := apply_nonneg _ _
  refine ⟨2^k*p f,by positivity,fun a => ?_⟩
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity)
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun z => f (z-a)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  have hx : ‖x‖ ≤ (1+‖x-a‖)*(1+‖a‖) := by
    have hh := norm_add_le (x-a) a
    rw [sub_add_cancel] at hh
    nlinarith [norm_nonneg a, norm_nonneg (x-a)]
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k,j))
    (le_refl k) (le_refl j) f (x-a)
  calc
    _ ≤ ((1+‖x-a‖)*(1+‖a‖))^k * ‖iteratedFDeriv ℝ j f (x-a)‖ := by gcongr
    _ = (1+‖x-a‖)^k * ‖iteratedFDeriv ℝ j f (x-a)‖ * (1+‖a‖)^k := by
      rw [mul_pow, mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

lemma translate_growth (f : SchwartzMap X ℂ) (p : Seminorm ℂ (SchwartzMap X ℂ))
    (hp : Continuous p) : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ a, p (translateTest a f) ≤ C*(1+‖a‖)^d := by
  obtain ⟨s,A,_,hA⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ X ℂ) p hp
  choose B hB hb using translate_seminorm f
  let M := ∑ i ∈ s, B i.1 i.2
  let d := s.sup Prod.fst
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => hB _ _
  refine ⟨A*M,d,mul_nonneg A.property hm,fun a => ?_⟩
  refine (hA (translateTest a f)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ A.property
  apply Seminorm.finset_sup_apply_le (by positivity)
  rintro ⟨k,j⟩ h
  have hl : B k j ≤ M := Finset.single_le_sum (f := fun i : ℕ × ℕ => B i.1 i.2)
    (fun _ _ => hB _ _) h
  exact (hb k j a).trans (mul_le_mul hl (pow_le_pow_right₀
    (le_add_of_nonneg_right (norm_nonneg a)) (Finset.le_sup (f := Prod.fst) h))
      (by positivity) hm)

end General

theorem zeroTest_growth (T : ZeroTest n →L[ℂ] ℂ) (f : Test n) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ (a : Events n) (g : ZeroTest n),
      g.val = translateTest a f → ‖T g‖ ≤ C * (1+‖a‖)^d := by
  have : PolynormableSpace ℂ (Test n) :=
    (schwartz_withSeminorms ℂ (Events n) ℂ).toPolynormableSpace
  obtain ⟨p,hp,hle⟩ := Seminorm.exists_le_comp_of_isInducing
    (f := (zeroDiagonal n).subtype) (p := T.toSeminorm) T.continuous.norm IsInducing.subtypeVal
  obtain ⟨C,d,hC,h⟩ := translate_growth f p hp
  refine ⟨C,d,hC,fun a g hg => ?_⟩
  have hb : ‖T g‖ ≤ p g.val := hle g
  rw [hg] at hb
  exact hb.trans (h a)

end TensorOS
