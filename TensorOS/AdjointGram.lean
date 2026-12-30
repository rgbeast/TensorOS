module

public import TensorOS.AdjointCovariance

@[expose] public section

/-!
# Real quadratic forms retain exactly the Hermitian part of the slab kernel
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


namespace TensorOS.CompactOS

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ} {P Q : Data r}

theorem Symmetries.change_order (h : Symmetries P)
    (i : Fin n → Index r) (j : Fin m → Index r) (σ : Fin n ≃ Fin m)
    (f : CoreTest n) (g : CoreTest m)
    (hi : ∀ k, j (σ k) = i k) (hg : ∀ x, g.val x = f.val (x ∘ σ)) :
    P j g = P i f := by
  have e : n = m := Fin.equiv_iff_eq.mp ⟨σ⟩
  subst m
  have hl : j = i ∘ σ.symm := by
    funext k
    exact (congrArg j (σ.apply_symm_apply k)).symm.trans (hi _)
  rw [hl]
  exact h.symmetry i σ.symm f g hg

lemma Symmetries.swap (h : Symmetries P) (a b : Chain r) :
    P (joined b.labels a.labels) (b.pair a) =
      P (joined a.labels b.labels) (mirror _ (a.pair b)) := by
  refine h.change_order _ _ (swapReflected _ _) _ _ ?_ ?_
  · intro k
    cases k using Fin.addCases <;>
      simp [joined,JointVacuum.join_order,swapReflected_left,swapReflected_right]
  intro x
  rw [mirror_apply]
  let y := theta (x ∘ swapReflected a.size b.size)
  have h₁ : first a.size b.size y = second b.size a.size x := by
    funext k
    simp [y,first,theta,second,swapReflected_left]
  have h₂ : second a.size b.size y = first b.size a.size x := by
    funext k
    simp [y,second,theta,first,swapReflected_right]
  change reflectedProduct b.slab.test a.slab.test x =
    conj (reflectedProduct a.slab.test b.slab.test y)
  rw [reflected_apply,reflected_apply,h₁,h₂,map_mul,starRingEnd_self_apply,mul_comm]

theorem gram_dual (h : Symmetries P) (a b : Chain r) :
    gram (dual P) a b = conj (gram P b a) := by
  rw [CompactOS.gram,CompactOS.gram,dual_apply,parity_joined,h.swap a b,map_mul,parity_conj]
  simp only [← mul_assoc,parity_sq,one_mul]

theorem gram_part (h : Symmetries P) (a b : Chain r) :
    gram (hermitianPart P) a b = (gram P a b + conj (gram P b a))/2 := by
  rw [← gram_dual h]
  simp only [CompactOS.gram,part_apply]
  ring

/-- A test only of the real part, allowing a skew-Hermitian component. -/
def RealPositive (P : Data r) :=
  ∀ {N : ℕ} (a : Fin N → Chain r) (c : Fin N → ℂ),
    0 ≤ ∑ i, ∑ j, (conj (c i) * c j * gram P (a i) (a j)).re

lemma Positive.real_part (p : Positive P) : RealPositive P := by
  intro N a c
  obtain ⟨b,hb,e⟩ := p Finset.univ a c
  simp only [← Complex.re_sum,e,Complex.ofReal_re]
  exact hb

def quadratic (P : Data r) {I : Type} (s : Finset I) (a : I → Chain r) (c : I → ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * gram P (a i) (a j)

theorem RealPositive.finite (p : RealPositive P) {I : Type}
    (s : Finset I) (a : I → Chain r) (c : I → ℂ) : 0 ≤ (quadratic P s a c).re := by
  classical
  let e := s.equivFin.symm
  have he := p (a ∘ Subtype.val ∘ e) (c ∘ Subtype.val ∘ e)
  rw [quadratic,← Finset.sum_attach]
  simp_rw [← Finset.sum_attach (s := s)]
  rw [show s.attach = Finset.univ from rfl]
  simp only [← Equiv.sum_comp e,Complex.re_sum]
  exact he

theorem quadratic_part (h : Symmetries P) {I : Type}
    (s : Finset I) (a : I → Chain r) (c : I → ℂ) :
    quadratic (hermitianPart P) s a c = ((quadratic P s a c).re : ℂ) := by
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  conv_rhs => lhs; rw [← Complex.ofReal_ofNat]
  rw [← Complex.ofReal_mul,← Complex.add_conj,quadratic,quadratic,map_sum]
  simp only [map_sum]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have e (i j : I) : 2 * (conj (c i) * c j * gram (hermitianPart P) (a i) (a j)) =
      conj (c i) * c j * gram P (a i) (a j) +
      conj (conj (c j) * c i * gram P (a j) (a i)) := by
    rw [gram_part h,map_mul,map_mul,starRingEnd_self_apply]
    ring
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,e]

theorem positive_part_iff (h : Symmetries P) : Positive (hermitianPart P) ↔ RealPositive P := by
  constructor
  · intro p N a c
    have e := p.real_part a c
    simp only [← Complex.re_sum] at e ⊢
    change 0 ≤ (quadratic (hermitianPart P) _ a c).re at e
    rwa [quadratic_part h,Complex.ofReal_re] at e
  intro p I s a c
  exact ⟨_,p.finite s a c,quadratic_part h s a c⟩

end TensorOS.CompactOS
