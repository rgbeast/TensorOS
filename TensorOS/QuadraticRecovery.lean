module

public import TensorOS.CoreProjection
public import TensorOS.ScanCode
public import TensorOS.SlabMotions

@[expose] public section

/-!
# Uniqueness from two-chain measurements with four interference phases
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

def origin : Scan.Centers := fun _ => ⟨fun i => time ((i.val:ℝ)+1),by
  constructor
  · intro i j hij
    simp only [time_time,add_lt_add_iff_right,Nat.cast_lt]
    exact hij
  intro i
  simp only [time_time]
  positivity⟩

theorem Axioms.ext (u : Axioms P) (v : Axioms Q)
    (h : ∀ a : Chain r, gram P (empty r) a = gram Q (empty r) a) :
    @Eq (Data r) P Q := by
  obtain ⟨S,⟨hs,b,_⟩,_⟩ := extension_iff.mp u
  obtain ⟨T,⟨ht,c,_⟩,_⟩ := extension_iff.mp v
  rw [← hs,← ht] at h ⊢
  simp only [gram_restrict,empty_packet,empty_left] at h
  have e : @S = @T := by
    funext n i
    apply (Scan.code_iff (origin n) i b c).mp
    intro j
    refine (Scan.returns j).mono fun k hk => ⟨hk,?_⟩
    rw [Scan.code,Scan.code,Scan.value,Scan.value,h]
  rw [e]

/-- The two input chains are the vacuum and a variable product.
Only four relative phases will be used. -/
def interference (P : Data r) (a : Chain r) (z : ℂ) :=
  quadratic P Finset.univ ![empty r,a] ![1,z]

lemma recover_complex (P : Data r) (a : Chain r) :
    interference P a 1 - interference P a (-1) -
      Complex.I * (interference P a Complex.I - interference P a (-Complex.I)) =
        4 * gram P (empty r) a := by
  simp [interference,quadratic,Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]
  ring

def Equivalent (P Q : Data r) : Prop :=
  ∀ a : Chain r, ∀ z : ℂ, z ∈ ({1,-1,Complex.I,-Complex.I} : Set ℂ) →
    (interference P a z).re = (interference Q a z).re

theorem part_eq_iff (p : Weak P) (q : Weak Q) :
    @Eq (Data r) (hermitianPart P) (hermitianPart Q) ↔ Equivalent P Q := by
  have key {U : Data r} (h : Weak U) (a : Chain r) (z : ℂ) :
      interference (hermitianPart U) a z = ((interference U a z).re : ℂ) :=
    quadratic_part h.invariance _ _ _
  constructor
  · intro e a z _
    apply Complex.ofReal_injective
    rw [← key p,← key q,e]
  intro h
  apply p.part.ext q.part
  intro a
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [← recover_complex,← recover_complex]
  simp only [key p,key q,h a 1 (by simp),h a (-1) (by simp),h a Complex.I (by simp),
    h a (-Complex.I) (by simp)]

theorem unique_part (h : Weak P) :
    ∃! Q : Data r, Axioms Q ∧ Equivalent P Q := by
  refine ⟨@hermitianPart _ r P,⟨h.part,(part_eq_iff h h.part.weak).mp (part_part P).symm⟩,?_⟩
  rintro Q ⟨a,e⟩
  exact (part_eq_of_self_dual a.self_dual).symm.trans ((part_eq_iff h a.weak).mpr e).symm

end TensorOS.CompactOS
