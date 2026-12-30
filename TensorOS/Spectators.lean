module

public import TensorOS.Tilt

@[expose] public section

/-!
# Keeping the other imaginary gaps in the cone during a tilt

A single adjacent pair is at equal imaginary height. No condition on the
real positions of any spectator is required.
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
open Forward (point imagPart)
open JointVacuum (adjacent)
variable {n : ℕ}

def Apart (k : Fin (n+1)) := {x : Events (n+2) | 0 < square (x k.succ - x k.castSucc)}

def Tied (k : Fin (n+1)) (y : Events (n+2)) :=
  y k.succ = y k.castSucc ∧ ∀ j : Fin (n+1), j ≠ k → Timelike (y j.succ - y j.castSucc)

lemma Tied.fixed {k : Fin (n+1)} {y : Events (n+2)} (hy : Tied k y) :
    rearrange (adjacent k) y = y := by
  funext j
  change y (Equiv.swap k.castSucc k.succ j) = _
  by_cases ha : j = k.castSucc
  · simp [ha,hy.1]
  by_cases hb : j = k.succ
  · simp [hb,hy.1]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

lemma timelike_open : IsOpen {x : Point | Timelike x} := by
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (show Continuous square by unfold square spaceSq; fun_prop) continuous_const)

lemma spectators {k : Fin (n+1)} {y : Events (n+2)} (hy : Tied k y) (x : Events (n+2))
    (d : Axis) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : Fin (n+1), j ≠ k →
      Timelike (imagPart (rotateC (tilt d t) _ (point x y)) j.succ -
        imagPart (rotateC (tilt d t) _ (point x y)) j.castSucc) := by
  apply eventually_all.mpr
  intro j
  by_cases hj : j = k
  · exact Eventually.of_forall fun _ h => (h hj).elim
  have hm := (Forward.imag_continuous _).comp (tilt_action_continuous d (point x y))
  have hc := ((continuous_apply j.succ).comp hm).sub ((continuous_apply j.castSucc).comp hm)
  apply Eventually.mono (hc.continuousAt.eventually (timelike_open.eventually_mem _))
  · exact fun _ h _ => h
  · simpa only [Function.comp_apply,Pi.sub_apply,tilt_zero,rotateC_one,Forward.imag_point,
      mem_ofPred_eq] using hy.2 j hj

theorem tied_rotatable {k : Fin (n+1)} {y x : Events (n+2)} (hy : Tied k y)
    (hx : x ∈ Apart k) : ∃ U : Mat, Rotation U ∧ rotateC U _ (point x y) ∈ tube _ := by
  obtain ⟨d,hd⟩ := tilt_spacelike hx
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) π := Ioo_mem_nhdsGT Real.pi_pos
  obtain ⟨t,ht,hj⟩ := (h.and ((spectators hy x d).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_, tilt_proper d t, tube_succ.mpr fun j => ?_⟩
  by_cases he : j = k
  · subst j
    rw [imag_gap _ _ _ _ _ hy.1]
    exact hd t ht
  · exact hj j he

end TensorOS
