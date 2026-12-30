module

public import TensorOS.RayTransport
public import TensorWightman.PositiveSpectrum

@[expose] public section

/-!
# Energy tests in every boosted time direction

A weakly increasing height can be tested by adding a small strictly
increasing height. A step in just one gap then reads off the
corresponding suffix energy in a chosen frame.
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
open MeasureTheory JointVacuum Forward
open TimeSections (up up_mem)
open scoped InnerProductSpace RealInnerProductSpace
namespace Boost
variable {n : ℕ} {T : Functional n} {p : Points n} {u : Fin n → ℝ}

def change (b : Space3) (n : ℕ) := linearPart (Frame.boostAt b) n

theorem change_volume (b : Space3) (n : ℕ) : MeasurePreserving (change b n) :=
  linear_volume _ _

lemma coordinate (b : Space3) (x : Point) :
    Last.pos.symm (front.symm (homogeneous (Frame.boostAt b) x)) =
      boost b (Last.pos.symm (front.symm x)) := by
  rw [homogeneous_apply,front.symm_apply_apply]
  have h : Last.out (Frame.boostAt b).lin.val.val = B b := Frame.linear_boost b
  have e := congrArg (fun L : Four →L[ℝ] Four => L (Last.pos.symm (front.symm x))) h
  simpa only [Last.out_apply,Last.pos.apply_symm_apply] using! e

lemma pairing_time (b : Space3) (r : ℝ) (p : Four) :
    ⟪Last.pos p,front.symm (homogeneous (Frame.boostAt b) (time r))⟫_ℝ =
      r * (boost b p).1 := by
  have he : Last.pos.symm (front.symm (time r)) = (r,0) := by
    ext <;> rfl
  rw [← Last.pos.apply_symm_apply (front.symm _),coordinate,he,inner_four]
  simp [boost,Pairing.dot]
  ring

def jump (k : Fin n) (r : ℝ) : Fin n → ℝ := fun j => if k ≤ j then r else 0

lemma jump_mono (k : Fin n) {r : ℝ} (hr : k ∈ afterFirst n → 0 ≤ r) :
    Monotone (jump k r) := by
  intro i j hij
  unfold jump
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (h.trans hij)).elim
  · exact hr (show k.val ≠ 0 by omega)
  · exact le_rfl

lemma jump_step (k j : Fin n) (r : ℝ) :
    Forward.step (up (jump k r)) j = if j = k then time r else 0 := by
  rw [Forward.step,Chronos.up_apply]
  by_cases hj : j.val = 0
  · rw [dite_eq_left hj]
    by_cases he : j = k
    · simp [jump,he]
    simp [jump,he,show ¬ k ≤ j by omega]
  rw [dite_eq_right hj,Chronos.up_apply]
  simp only [jump,Fin.le_def]
  by_cases he : j = k
  · rw [ite_eq_left he,ite_eq_left (by omega),ite_eq_right (by omega),time_zero,sub_zero]
  rw [ite_eq_right he]
  by_cases h : k.val ≤ j.val
  · rw [ite_eq_left h,ite_eq_left (by omega),sub_self]
  rw [ite_eq_right h,ite_eq_right (by omega),sub_self]

theorem jump_test (b : Space3) (k : Fin n) (r : ℝ) :
    p ∈ Forward.halfspace (change b n (up (jump k r))) ↔ 0 ≤ r * (boost b (p k)).1 := by
  change (Forward.height n _ p).re ≤ 0 ↔ _
  rw [height_re,neg_nonpos,Finset.sum_eq_single k]
  · rw [change,linear_step,jump_step,ite_eq_left rfl,pairing_time]
  · intro j _ hj
    rw [change,linear_step,jump_step,ite_eq_right hj,map_zero,map_zero,inner_zero_right]
  · simp

end Boost

end TensorOS
