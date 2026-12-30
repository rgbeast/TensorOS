module

public import ScalarReflection

@[expose] public section

/-!
# Collecting repeated arities before invoking scalar reflection positivity

The regrouping follows TensorWightman.ScalarPositivity (Apache-2.0).
The reflection uses Euclidean time, and the support proof keeps every
component inside the strict positive-time region.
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

namespace TensorOS.ScalarCheck
open OSReconstructionAudit (OS arityLinearGrowth)
open Scalar (rank label)
variable {n m : ℕ} {I : Type} (A : OS 3)

open OSReconstructionAudit (Borchers)

def slot (p : Packet rank) (n : ℕ) : Test n :=
  if h : p.size = n then h ▸ p.test else 0

@[simp] lemma slot_self (p : Packet rank) : slot p p.size = p.test := by simp [slot]

lemma slot_support (p : Packet rank) (n : ℕ) : tsupport ⇑(slot p n) ⊆ positiveTimes n := by
  by_cases h : p.size = n
  · subst n
    rw [slot_self]
    exact p.support
  simp [slot,h]

variable (s : Finset I) (a : I → Packet rank) (c : I → ℂ)

def assemble (s : Finset I) (a : I → Packet rank) (c : I → ℂ) : Borchers 3 where
  funcs n := ∑ i ∈ s, c i • slot (a i) n
  bound := s.sup (fun i => (a i).size)
  bound_spec n hn := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have ht : (a i).size < n :=
      lt_of_le_of_lt (Finset.le_sup (f := fun j => (a j).size) hi) hn
    simp [slot,ht.ne]

lemma assemble_support (n : ℕ) : tsupport ⇑((assemble s a c).funcs n) ⊆ positiveTimes n := by
  classical
  change tsupport ⇑(∑ i ∈ s, c i • slot (a i) n) ⊆ positiveTimes n
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (tsupport_add _ _).trans (union_subset
      ((tsupport_smul_subset_right (fun _ => c i) _).trans (slot_support _ _)) ih)

lemma form_sum_left (F : I → Test n) (g : Test m) :
    form A (∑ i ∈ s, c i • F i) g = ∑ i ∈ s, conj (c i) * form A (F i) g := by
  have he : reflectedProduct (∑ i ∈ s, c i • F i) g =
      ∑ i ∈ s, conj (c i) • reflectedProduct (F i) g := by
    ext x
    simp only [reflected_apply,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
      map_sum,map_mul,Finset.sum_mul,mul_assoc]
  simp only [form,he,map_sum,map_smul,smul_eq_mul]

lemma form_sum_right (f : Test n) (G : I → Test m) :
    form A f (∑ i ∈ s, c i • G i) = ∑ i ∈ s, c i * form A f (G i) := by
  have he : reflectedProduct f (∑ i ∈ s, c i • G i) =
      ∑ i ∈ s, c i • reflectedProduct f (G i) := by
    ext x
    simp only [reflected_apply,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [form,he,map_sum,map_smul,smul_eq_mul]

lemma form_zero_left (n : ℕ) (g : Test m) : form A (0 : Test n) g = 0 := by
  have he : reflectedProduct (0 : Test n) g = 0 := by ext x; simp [reflected_apply]
  rw [form,he,map_zero]

lemma form_zero_right (f : Test n) (m : ℕ) : form A f (0 : Test m) = 0 := by
  have he : reflectedProduct f (0 : Test m) = 0 := by ext x; simp [reflected_apply]
  rw [form,he,map_zero]

lemma collect_left (g : Test m) :
    let F := assemble s a c
    (∑ n ∈ Finset.range (F.bound+1), form A (F.funcs n) g) =
      ∑ i ∈ s, conj (c i) * form A (a i).test g := by
  simp only [assemble,form_sum_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (a i).size (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (a j).size) hi))),slot_self]
  intro k _ hk
  rw [slot,dite_eq_right hk.symm,form_zero_left,mul_zero]

lemma collect_right (f : Test n) :
    let F := assemble s a c
    (∑ m ∈ Finset.range (F.bound+1), form A f (F.funcs m)) =
      ∑ i ∈ s, c i * form A f (a i).test := by
  simp only [assemble,form_sum_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (a i).size (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (a j).size) hi))),slot_self]
  intro k _ hk
  rw [slot,dite_eq_right hk.symm,form_zero_right,mul_zero]

theorem assembled :
    let F := assemble s a c
    (∑ n ∈ Finset.range (F.bound+1), ∑ m ∈ Finset.range (F.bound+1),
      form A (F.funcs n) (F.funcs m)) =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * reflectedForm (scalar A) (a i) (a j) := by
  let F := assemble s a c
  refine (Finset.sum_congr rfl (fun n _ => collect_right A s a c (F.funcs n))).trans ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum,collect_left A s a c,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [form_eq]
  ring

theorem reflection : E2 (scalar A) := by
  refine RealE2.matrix ?_ (reality A) (symmetry A)
  intro I s a c
  have h := sequence_positive A (assemble s a c) (assemble_support s a c)
  rwa [assembled] at h

theorem axioms (h : arityLinearGrowth A) : Euclidean (scalar A) :=
  ⟨⟨normalized A h,invariance A,reflection A,cluster A⟩,symmetry A⟩

end TensorOS.ScalarCheck
