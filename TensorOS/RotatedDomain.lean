module

public import TensorOS.AnalyticTrace

@[expose] public section

/-!
# Symmetries of the union of Wick charts

The tube here constrains only successive differences. Every common
complex translation therefore preserves the whole union.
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
variable {n : ℕ} {U V : Mat} {z : ComplexPoints n}

theorem Rotation.mul (hu : Rotation U) (hv : Rotation V) : Rotation (U * V) := by
  constructor
  · rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hu.1,one_mul,hv.1]
  · rw [Matrix.det_mul,hu.2,hv.2,one_mul]

theorem rotateC_mul (U V : Mat) (z : ComplexPoints n) :
    rotateC U n (rotateC V n z) = rotateC (U*V) n z := by
  obtain ⟨x,y,rfl⟩ := wick_span z
  have he (x : Events n) : move U 0 (move V 0 x) = move (U*V) 0 x := by
    funext k
    simp only [move,add_zero,mulVec_mulVec]
  simp only [map_add,map_smul,rotateC_wick,he]

namespace Separated

lemma rotate_mem (hu : Rotation U) (hz : z ∈ rotated n) : rotateC U n z ∈ rotated n := by
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  let q : Chart n := ⟨p.matrix * Uᵀ,p.proper.mul hu.transpose,p.perm⟩
  apply q.subset
  change rearrangeC p.perm (rotateC (p.matrix * Uᵀ) n (rotateC U n z)) ∈ tube n
  rw [rotateC_mul,Matrix.mul_assoc,hu.1,mul_one]
  exact hp

lemma permute_mem (σ : Equiv.Perm (Fin n)) (hz : z ∈ rotated n) :
    rearrangeC σ z ∈ rotated n := by
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  let q : Chart n := ⟨p.matrix,p.proper,p.perm.trans σ.symm⟩
  apply q.subset
  have he : q.change (rearrangeC σ z) = p.change z := by
    funext k
    change complexMatrix p.matrix *ᵥ z (σ (σ.symm (p.perm k))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [Chart.region,mem_preimage,he]
  exact hp

abbrev Shift := Fin 4 → ℂ

def shift (t : Shift) (z : ComplexPoints n) : ComplexPoints n := fun k => z k + t

lemma shift_tube (t : Shift) (hz : z ∈ tube n) : shift t z ∈ tube n := by
  cases n with
  | zero =>
    rw [tube,Forward.domain,mem_preimage,Forward.directions_iff]
    exact fun i => Fin.elim0 i
  | succ n =>
    rw [tube_succ]
    intro i
    have he : Forward.imagPart (shift t z) i.succ - Forward.imagPart (shift t z) i.castSucc =
        Forward.imagPart z i.succ - Forward.imagPart z i.castSucc := by
      funext j
      simp [Forward.imagPart,shift]
    rw [he]
    exact tube_succ.mp hz i

lemma shift_mem (t : Shift) (hz : z ∈ rotated n) : shift t z ∈ rotated n := by
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  apply p.subset
  have he : p.change (shift t z) = shift (complexMatrix p.matrix *ᵥ t) (p.change z) := by
    funext k
    exact mulVec_add (complexMatrix p.matrix) (z (p.perm k)) t
  rw [Chart.region,mem_preimage,he]
  exact shift_tube _ hp

end Separated

end TensorOS
