module

public import TensorOS.CartesianSpan
public import TensorOS.CartesianSymmetry
public import TensorOS.ProjectedReconstruction

@[expose] public section

/-!
# The channel pairing and its Hermitian part in tensor coordinates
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

structure Generator where
  size : ℕ
  labels : Fin size → A.Label
  slab : Slab size

def onBasis (a : Chain A.rank) (u : A.Terms a.labels) : A.Generator :=
  ⟨a.size,A.word a.labels u,a.slab⟩

/-- A single pair test in native labels. -/
def pairTest (p q : A.Generator) : CoreTest (p.size+q.size) :=
  let a : Chain Scalar.rank := ⟨p.size,fun _ => Scalar.label,p.slab⟩
  let b : Chain Scalar.rank := ⟨q.size,fun _ => Scalar.label,q.slab⟩
  a.pair b

def kernel (X : Shell.Forms A.Label) (p q : A.Generator) :=
  (A.parityOf p.labels : ℂ) * X _ (joined p.labels q.labels) (A.pairTest p q)

def hermitian (X : Shell.Forms A.Label) (p q : A.Generator) :=
  (A.kernel X p q + conj (A.kernel X q p))/2

def combinePair (H : A.Generator → A.Generator → ℂ) (a b : Chain A.rank) :=
  ∑ u : A.Terms a.labels, ∑ v : A.Terms b.labels,
    A.coeff a.labels u * A.coeff b.labels v *
      H (A.onBasis a u) (A.onBasis b v)

theorem gram_lift (X : Shell.Forms A.Label) (a b : Chain A.rank) :
    gram (A.lift X) a b = A.combinePair (A.kernel X) a b := by
  rw [CompactOS.gram,A.pair,combinePair]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  let i := A.word a.labels u
  let j := A.word b.labels v
  have he : A.kernel X (A.onBasis a u) (A.onBasis b v) =
      (A.parityOf i : ℂ) * X _ (joined i j) (a.pair b) := rfl
  rw [he,← mul_assoc,← mul_assoc,← A.coeff_sign]
  unfold i j
  ring

variable {A} {X : Shell.Forms A.Label}

theorem gram_projected (h : A.Invariant X) (a b : Chain A.rank) :
    gram (hermitianPart (A.lift X)) a b = A.combinePair (A.hermitian X) a b := by
  rw [gram_part h.symmetries,A.gram_lift,A.gram_lift]
  simp only [combinePair,map_sum]
  conv_lhs => lhs; rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hermitian,map_mul,map_mul,A.coeff_real,A.coeff_real]
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (A) in
def vectors (v : A.Generator → H) (a : Chain A.rank) :=
  A.combine (fun i => v ⟨a.size,i,a.slab⟩) a.labels

theorem inner_vectors {v : A.Generator → H} {K : A.Generator → A.Generator → ℂ}
    (h : ∀ a b, ⟪v a,v b⟫_ℂ = K a b) (a b : Chain A.rank) :
    ⟪A.vectors v a,A.vectors v b⟫_ℂ = A.combinePair K a b := by
  simp only [vectors,combine,inner_sum,sum_inner,inner_smul_left,inner_smul_right,
    A.coeff_real,h,Finset.mul_sum]
  rw [Finset.sum_comm,combinePair]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [onBasis]
  ring

theorem lift_positive (p : MatrixPositive (A.kernel X)) : Positive (A.lift X) := by
  let V : EuclideanStates.ReflectionData A.Generator := ⟨A.kernel X,p⟩
  intro α s a c
  exact matrix_of_vectors (A.vectors V.vector) (fun p q =>
    (inner_vectors V.inner p q).trans (A.gram_lift X p q).symm) s a c

theorem lift_real (h : A.Invariant X) (p : MatrixPositive (A.hermitian X)) :
    RealPositive (A.lift X) := by
  let V : EuclideanStates.ReflectionData A.Generator := ⟨A.hermitian X,p⟩
  apply (positive_part_iff h.symmetries).mp
  exact matrix_of_vectors (A.vectors V.vector) fun a b =>
    (inner_vectors V.inner a b).trans (gram_projected h a b).symm

theorem span_vectors (v : A.Generator → H) :
    Submodule.span ℂ (range (A.vectors v)) = Submodule.span ℂ (range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨A.onBasis a u,rfl⟩))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n,l,p⟩,rfl⟩
  have h := A.span_eq (fun i => v ⟨n,i,p⟩)
  refine le_trans (le_of_eq h.symm) (Submodule.span_mono ?_) (Submodule.subset_span (mem_range_self l))
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨n,i,p⟩,rfl⟩

end Family

end TensorOS.Cartesian
