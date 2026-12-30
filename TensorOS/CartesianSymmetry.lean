module

public import TensorOS.CartesianFamily

@[expose] public section

/-!
# Ordinary array covariance gives the tensor rotation identity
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


namespace TensorOS.Cartesian

open MeasureTheory
variable {n m : ℕ}

namespace Family
variable {I : Type} (A : Family I)

open CompactOS

variable (X : Shell.Forms A.Label)

structure Invariant : Prop where
  unit : ∀ (a : Fin 0 → A.Label) (f : CoreTest 0), X _ a f = f.val 0
  translation : ∀ {n : ℕ} (a : Fin n → A.Label) (v : Point) (f g : CoreTest n),
    (∀ x, g.val x = f.val (fun k => x k + v)) → X n a f = X n a g
  permutation : ∀ {n : ℕ} (a : Fin n → A.Label) (σ : Equiv.Perm (Fin n)) (f g : CoreTest n),
    (∀ x, g.val x = f.val (x ∘ σ.symm)) → X n (a ∘ σ) g = X n a f
  rotation : ∀ {n : ℕ} (a : Fin n → A.Label) (R : Proper4) (f g : CoreTest n),
    (∀ x, g.val x = f.val (fun k => R.val *ᵥ x k)) →
    X n a g = ∑ b : ∀ k, Fin (A.dim (a k).1),
      ((∏ k, (A.action (a k).1).D R (b k) (a k).2 : ℝ) : ℂ) *
        X n (fun k => ⟨(a k).1,b k⟩) f

variable {A X} (h : A.Invariant X)

include h in
theorem Invariant.unit_lift : UnitValue (A.lift X) := by
  intro i f
  rw [A.empty X i Fin.elim0,h.unit]

include h in
lemma Invariant.permute (i : Fin n → Index A.rank) (σ : Equiv.Perm (Fin n))
    (f g : CoreTest n) (hg : ∀ x, g.val x = f.val (x ∘ σ.symm)) :
    A.lift X (i ∘ σ) g = A.lift X i f := by
  let e : A.Terms i ≃ A.Terms (i ∘ σ) := Equiv.piCongrLeft' (fun k => A.slot (i k)) σ.symm
  rw [lift_apply,lift_apply,← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : A.word (i ∘ σ) (e u) = A.word i u ∘ σ := rfl
  have hc : A.coeff (i ∘ σ) (e u) = A.coeff i u :=
    Equiv.prod_comp σ (fun k => A.entry (i k) (u k))
  rw [he,hc,h.permutation _ _ f g hg]

lemma entry_transform (i : Index A.rank) (R : Proper4) (l : A.slot i) :
    (∑ b : Tuple (A.rank i.1), (∏ j, (R.val (b j) (i.2 j) : ℂ)) *
      A.entry ⟨i.1,b⟩ l) = ∑ k, A.entry i k * ((A.action i.1.sector).D R l k : ℂ) := by
  have hc := congrArg Complex.ofReal
    ((A.action i.1.sector).transform i.1.column i.1.right i.2 R l)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,coordinate,ContinuousMap.coe_mk,
    Complex.ofReal_prod,inc] at hc
  exact hc.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)

variable (A) in
def row (i : Fin n → Index A.rank) (R : Proper4) (l : A.Terms i) :=
  ∏ k, ∑ j, A.entry (i k) j * ((A.action (i k).1.sector).D R (l k) j : ℂ)

lemma row_rotation (i : Fin n → Index A.rank) (R : Proper4) (l : A.Terms i) :
    (∑ b : Indices i, tensorEntry (liftMat R.val) i b * A.coeff (reindex i b) l) =
      A.row i R l := by
  unfold row
  simp_rw [← entry_transform]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

include h in
theorem Invariant.rotate (i : Fin n → Index A.rank) (U : Mat) (hu : Rotation U)
    (f g : CoreTest n) (he : ∀ x, g.val x = f.val (fun k => U *ᵥ x k)) :
    (∑ b : Indices i, tensorEntry (liftMat U) i b * A.lift X (reindex i b) f) =
      A.lift X i g := by
  let R : Proper4 := ⟨U,(mem_orthogonalGroup_iff' _ _).mpr hu.1,hu.2⟩
  have hl (b : Indices i) : A.lift X (reindex i b) f =
      ∑ l : A.Terms i, A.coeff (reindex i b) l * X n (A.word i l) f :=
    A.lift_apply _ _ _
  have hr (u : A.Terms i) : X n (A.word i u) g =
      ∑ l : A.Terms i, ((∏ k, (A.action (i k).1.sector).D R (l k) (u k) : ℝ) : ℂ) *
          X n (A.word i l) f := h.rotation _ R f g he
  simp only [hl,lift_apply,hr,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,row_rotation (R := R)]
  simp only [row,Fintype.prod_sum,Finset.prod_mul_distrib,Complex.ofReal_prod]
  rfl

include h in
theorem Invariant.symmetries : Symmetries (A.lift X) := by
  refine ⟨?_,h.rotate,h.permute⟩
  intro n i v f g he
  simp only [lift_apply,h.translation _ v f g he]

end Family

end TensorOS.Cartesian
