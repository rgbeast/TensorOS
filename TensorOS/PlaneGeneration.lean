module

public import TensorOS.PlaneReduction

@[expose] public section

/-!
# Generation of SO(4) by the three time-space planes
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
variable {U : Mat}

theorem last_axis (h : Rotation U) (hf : ∀ j : Fin 3, U j.succ = (1:Mat) j.succ) :
    U = 1 := by
  have hc (j : Fin 3) : Uᵀ j.succ = (1:Mat) j.succ := by
    apply unit_row h.transpose
    intro k
    rw [Matrix.transpose_apply,hf]
    simp [Matrix.one_apply,eq_comm]
  have hu : U = diagonal (fun k => if k = 0 then U 0 0 else 1) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        change Uᵀ j.succ 0 = _
        rw [hc]
        simp [Ne.symm j.succ_ne_zero]
    | succ i =>
      rw [hf]
      simp [Matrix.one_apply,Matrix.diagonal_apply]
  have he := h.2
  rw [hu,Matrix.det_diagonal,Fin.prod_univ_succ] at he
  have h0 : U 0 0 = 1 := by simpa using he
  simpa only [h0,ite_self,Matrix.diagonal_one] using hu

theorem finish (A : Finset (Fin 3)) (h : Rotation U)
    (hf : ∀ j ∉ A, U (Fin.succ j) = (1:Mat) j.succ) : Generated U := by
  induction A using Finset.induction_on generalizing U with
  | empty =>
    rw [last_axis h (fun j => hf j (by simp))]
    exact Generated.one
  | @insert k A hk ih =>
    obtain ⟨V,hv,hr,hz,he⟩ := clear_rows (insert k A) h k.succ
    have hu (i : Fin 3) : V i.succ k.succ = 0 := by
      by_cases hi : i ∈ insert k A
      · exact hz i hi
      have hn : i ≠ k := by rintro rfl; simp at hi
      rw [he i hi,hf i hi]
      simp [hn]
    obtain ⟨s,hs⟩ := quarter k hv hu
    apply hr
    apply undo k s
    apply ih (Separated.multiply (proper k s) hv)
    intro i hi
    by_cases heq : i = k
    · exact heq.symm ▸ hs
    have hn : i ∉ insert k A := by simp [heq,hi]
    rw [other_row heq,he i hn,hf i hn]

theorem generated_iff : Generated U ↔ Rotation U :=
  ⟨Generated.rotation,fun h => finish Finset.univ h (by simp)⟩

end Planes

end TensorOS
