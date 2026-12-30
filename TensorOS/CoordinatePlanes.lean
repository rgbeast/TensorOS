module

public import TensorOS.RotationFlow

@[expose] public section

/-!
# The three coordinate time-space planes

We use the same rotations for the generation of SO(4) and for the
choice of a separating time direction in the clustering argument.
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

def axis (j : Fin 3) : Axis where
  e := (if j = 0 then 1 else 0,if j = 1 then 1 else 0,if j = 2 then 1 else 0)
  unit := by fin_cases j <;> norm_num [Pairing.dot]

def turn (j : Fin 3) := tilt (axis j)

lemma proper (j : Fin 3) (s : ℝ) : Rotation (turn j s) := tilt_proper _ _

lemma proj (j : Fin 3) (x : Point) : Boost.proj (axis j) x = x j.succ := by
  fin_cases j <;> norm_num [Boost.proj,axis,Pairing.dot,v3,Fin.succ]

lemma vector (j k : Fin 3) : Boost.axis (axis j) k.succ = if k = j then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [Boost.axis,axis]

lemma first (j : Fin 3) (s : ℝ) (x : Point) :
    (turn j s *ᵥ x) 0 = Real.cos s * x 0 + Real.sin s * x j.succ := by
  rw [turn,Boost.tilt_point]
  simp [proj]
  ring

lemma second (j : Fin 3) (s : ℝ) (x : Point) :
    (turn j s *ᵥ x) j.succ = Real.cos s * x j.succ - Real.sin s * x 0 := by
  rw [turn,Boost.tilt_point]
  simp [proj,time,vector]
  ring

lemma rest {j k : Fin 3} (h : k ≠ j) (s : ℝ) (x : Point) :
    (turn j s *ᵥ x) k.succ = x k.succ := by
  rw [turn,Boost.tilt_point]
  simp [vector,time,h]

lemma inverse (j : Fin 3) (s : ℝ) : turn j (-s) * turn j s = 1 := by
  apply Matrix.mulVec_injective
  funext x k
  rw [← mulVec_mulVec,one_mulVec]
  cases k using Fin.cases with
  | zero =>
    rw [first,second,first,Real.cos_neg,Real.sin_neg]
    linear_combination x 0 * Real.sin_sq_add_cos_sq s
  | succ k =>
    by_cases he : k = j
    · subst k
      rw [second,first,second,Real.cos_neg,Real.sin_neg]
      linear_combination x j.succ * Real.sin_sq_add_cos_sq s
    rw [rest he,rest he]

lemma clear (j : Fin 3) (x : Point) : ∃ s, (turn j s *ᵥ x) j.succ = 0 := by
  let z : ℂ := ⟨x 0,x j.succ⟩
  refine ⟨z.arg,?_⟩
  rw [second]
  have ht : ‖z‖ * Real.cos z.arg = x 0 := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin z.arg = x j.succ := Complex.norm_mul_sin_arg z
  rw [← ht,← hs]
  ring

end Planes

end TensorOS
