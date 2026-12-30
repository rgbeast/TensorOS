module

public import TensorOS.CoordinatePlanes
public import TensorOS.TimeProjection

@[expose] public section

/-!
# Elimination of columns by rotations involving the time coordinate

A fixed spatial row can be kept unchanged throughout the next reduction.
After reducing the selected column to the time axis one further quarter
turn fixes its spatial row as well.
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
namespace Planes
variable {U V : Mat} {k : Fin 4}

inductive Generated : Mat → Prop
  | one : Generated 1
  | step (j : Fin 3) (s : ℝ) {V : Mat} : Generated V → Generated (turn j s * V)

theorem Generated.rotation (h : Generated U) : Rotation U := by
  induction h with
  | one => simp [Rotation]
  | step j s _ ih => exact Separated.multiply (proper j s) ih

lemma undo (j : Fin 3) (s : ℝ) (h : Generated (turn j s * U)) : Generated U := by
  simpa only [← Matrix.mul_assoc,inverse,one_mul] using Generated.step j (-s) h

lemma col_mul (V U : Mat) (k : Fin 4) :
    (V*U).col k = V *ᵥ U.col k := by
  rw [← Matrix.mulVec_single_one,← Matrix.mulVec_single_one,mulVec_mulVec]

lemma other_row {i j : Fin 3} (h : i ≠ j) (s : ℝ) (U : Mat) :
    (turn j s * U) i.succ = U i.succ := funext fun k => rest h s (U.col k)

theorem clear_rows (A : Finset (Fin 3)) (hu : Rotation U) (k : Fin 4) :
    ∃ V, Rotation V ∧ (Generated V → Generated U) ∧
      (∀ j ∈ A, V j.succ k = 0) ∧ (∀ j ∉ A, V j.succ = U j.succ) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨U,hu,id,by simp,by simp⟩
  | @insert j A hj ih =>
    obtain ⟨V,hv,hr,hz,hf⟩ := ih
    obtain ⟨s,hs⟩ := clear j (V.col k)
    refine ⟨turn j s * V,Separated.multiply (proper j s) hv,hr ∘ undo j s,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|ha
      · exact hs
      · rw [other_row (ne_of_mem_of_not_mem ha hj),hz i ha]
    · intro i hi
      rw [Finset.mem_insert,not_or] at hi
      rw [other_row hi.1,hf i hi.2]

lemma unit_row (hu : Rotation U) (hc : ∀ j, U j k = (1:Mat) j k) :
    U k = (1:Mat) k := by
  funext b
  have h : (Uᵀ * U) b k = (1:Mat) b k := by rw [hu.1]
  rw [Matrix.mul_apply] at h
  simp only [hc,Matrix.one_apply,Matrix.transpose_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  simpa [Matrix.one_apply,eq_comm] using h

lemma unit_axis (hu : Rotation U) (hz : ∀ j : Fin 3, U j.succ k = 0) :
    U 0 k = 1 ∨ U 0 k = -1 := by
  have he : (Uᵀ * U) k k = (1:ℝ) := by rw [hu.1]; simp
  rw [Matrix.mul_apply,Fin.sum_univ_succ] at he
  simp only [Matrix.transpose_apply,hz,mul_zero,Finset.sum_const_zero,add_zero] at he
  exact (sq_eq_one_iff).mp (by rwa [pow_two])

lemma quarter (j : Fin 3) (hu : Rotation U) (hz : ∀ i : Fin 3, U i.succ j.succ = 0) :
    ∃ s, (turn j s * U) j.succ = (1:Mat) j.succ := by
  have he : ∃ s : ℝ, Real.cos s = 0 ∧ -(Real.sin s) * U 0 j.succ = 1 := by
    rcases unit_axis hu hz with ht|ht
    · exact ⟨-(π/2),by simp,by simp [ht]⟩
    · exact ⟨π/2,by simp,by simp [ht]⟩
  obtain ⟨s,hc,hs⟩ := he
  refine ⟨s,unit_row (Separated.multiply (proper j s) hu) ?_⟩
  intro k
  change ((turn j s * U).col j.succ) k = _
  rw [col_mul]
  cases k using Fin.cases with
  | zero =>
    rw [first]
    simp [hc,Matrix.col,hz,Ne.symm j.succ_ne_zero]
  | succ k =>
    by_cases h : k = j
    · subst k
      rw [second]
      simpa [hc,Matrix.col] using hs
    rw [rest h]
    simp [Matrix.col,hz,h]

end Planes

end TensorOS
