module

public import TensorOS.CartesianDecoder

@[expose] public section

/-!
# Equivalence of the two reflection tests with their tensor versions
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
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def recover (z : Chain A.rank → V) (p : A.Generator) :=
  A.decode (fun i => z ⟨p.size,i,p.slab⟩) p.labels

theorem recover_vectors (v : A.Generator → V) : A.recover (A.vectors v) = v := by
  funext p
  exact A.decode_combine (fun l => v ⟨p.size,l,p.slab⟩) p.labels

variable {A} {K : A.Generator → A.Generator → ℂ}
  {z : Chain A.rank → V}

theorem recover_left (e : ∀ a b, ⟪z a,z b⟫_ℂ = A.combinePair K a b)
    (p : A.Generator) (b : Chain A.rank) :
    ⟪A.recover z p,z b⟫_ℂ = ∑ v : A.Terms b.labels,
      A.coeff b.labels v * K p (A.onBasis b v) := by
  have h (i : Fin p.size → Index A.rank) :
      ⟪z ⟨p.size,i,p.slab⟩,z b⟫_ℂ =
        A.combine (fun l => ∑ v : A.Terms b.labels, A.coeff b.labels v *
          K ⟨p.size,l,p.slab⟩ (A.onBasis b v)) i := by
    rw [e]
    simp only [combinePair,combine,smul_eq_mul,Finset.mul_sum,← mul_assoc]
    rfl
  simp only [recover,decode,sum_inner,inner_smul_left,Complex.conj_ofReal,h]
  exact A.decode_combine (fun l => ∑ v : A.Terms b.labels, A.coeff b.labels v *
    K ⟨p.size,l,p.slab⟩ (A.onBasis b v)) p.labels

theorem recover_both (e : ∀ a b, ⟪z a,z b⟫_ℂ = A.combinePair K a b)
    (p q : A.Generator) : ⟪A.recover z p,A.recover z q⟫_ℂ = K p q := by
  have h (i : Fin q.size → Index A.rank) :
      ⟪A.recover z p,z ⟨q.size,i,q.slab⟩⟫_ℂ =
        A.combine (fun l => K p ⟨q.size,l,q.slab⟩) i := recover_left e p _
  conv_lhs => rhs; unfold recover decode
  simp only [inner_sum,inner_smul_right,h]
  exact A.decode_combine (fun l => K p ⟨q.size,l,q.slab⟩) q.labels

theorem positive_back (h : MatrixPositive (A.combinePair K)) : MatrixPositive K := by
  let V : EuclideanStates.ReflectionData (Chain A.rank) := ⟨_,h⟩
  intro α s a c
  exact matrix_of_vectors (A.recover V.vector) (recover_both V.inner) s a c

variable {X : Shell.Forms A.Label}

theorem positive_iff : Positive (A.lift X) ↔ MatrixPositive (A.kernel X) := by
  refine ⟨fun h => positive_back ?_,lift_positive⟩
  rw [show A.combinePair (A.kernel X) = gram (A.lift X) from
    (funext fun a => funext (A.gram_lift X a)).symm]
  exact h

theorem real_iff (h : A.Invariant X) :
    RealPositive (A.lift X) ↔ MatrixPositive (A.hermitian X) := by
  refine ⟨fun p => positive_back ?_,lift_real h⟩
  rw [show A.combinePair (A.hermitian X) = gram (hermitianPart (A.lift X)) from
    (funext fun a => funext (gram_projected h a)).symm]
  exact (positive_part_iff h.symmetries).mpr p

end Family

end TensorOS.Cartesian
