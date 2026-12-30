module

public import TensorOS.TimeBoundary

@[expose] public section

/-!
# Transport of a one-direction boundary by a real linear coordinate map

Only a linear change of integration variables is used. The result
allows the energy estimate to be used in frames in which the original
wave is not known to be holomorphic.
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
variable {n : ℕ} {G H : ComplexPoints n → ℂ} {y : RealPoints n} {T : Functional n}
namespace Rays

def pre (e : Events n ≃L[ℝ] Events n) (G : ComplexPoints n → ℂ) (z : ComplexPoints n) :=
  G (point (e.symm (Forward.realPart z)) (e.symm (imagPart z)))

def push (e : Events n ≃L[ℝ] Events n) (T : Functional n) :=
  T.comp (((transport n).symm.trans ((changeVariables e).trans (transport n))).toContinuousLinearMap)

variable (e : Events n ≃L[ℝ] Events n)

lemma pre_point (G : ComplexPoints n → ℂ) (x y : Events n) (s : ℝ) :
    pre e G (point x (s • e y)) = G (point (e.symm x) (s • y)) := by
  rw [pre,real_point,imag_point,_root_.map_smul,e.symm_apply_apply]

lemma pre_ray (G : ComplexPoints n → ℂ) (x y : Events n) (z : ℂ) :
    pre e G (ray x (e y) z) = G (ray (e.symm x) y z) := by
  rw [ray_eq,ray_eq,pre_point,map_add,_root_.map_smul,e.symm_apply_apply]

def cost := 1 + ‖e.symm.toContinuousLinearMap‖

lemma cost_pos : 0 < cost e := by unfold cost; positivity

lemma bound (x : Events n) (N : ℕ) :
    (1 + ‖e.symm x‖)^N ≤ cost e ^ N * (1 + ‖x‖)^N := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have he : ‖e.symm x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖x‖ :=
    e.symm.toContinuousLinearMap.le_opNorm x
  unfold cost
  nlinarith [norm_nonneg x,norm_nonneg e.symm.toContinuousLinearMap]

theorem regular (h : OnRay G y) : OnRay (pre e G) (e y) := by
  refine ⟨fun {s} hs => ?_,fun x => ?_,fun a b ha hb => ?_⟩
  · simp only [pre_point]
    exact (h.continuous hs).comp e.symm.continuous
  · simp only [pre_ray]
    exact h.holomorphic _
  obtain ⟨C,N,hp,he⟩ := h.polynomial a b ha hb
  have := cost_pos e
  refine ⟨C*cost e^N,N,by positivity,fun s hs x => ?_⟩
  rw [pre_point,mul_assoc]
  exact (he _ hs _).trans (mul_le_mul_of_nonneg_left (bound e x N) hp.le)

theorem far (h : FarBound G y) : FarBound (pre e G) (e y) := by
  obtain ⟨C,N,M,hp,he⟩ := h
  have := cost_pos e
  refine ⟨C*cost e^M,N,M,by positivity,fun t ht x => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  rw [pre_point,mul_right_comm C,mul_assoc]
  exact (he _ ht _).trans (mul_le_mul_of_nonneg_left (bound e x M) (by positivity))

lemma push_apply (T : Functional n) (f : Test n) :
    push e T (transport n f) = T (transport n (changeVariables e f)) := by
  change T (transport n (changeVariables e ((transport n).symm (transport n f)))) = _
  rw [(transport n).symm_apply_apply]

theorem trace (he : MeasurePreserving e) (h : FullTrace G y T) :
    FullTrace (pre e G) (e y) (push e T) := by
  intro f
  rw [push_apply]
  apply (h (changeVariables e f)).congr
  intro s
  rw [evaluate,evaluate,← he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun x => pre e G (point x (s • e y)) * f x)]
  simp only [pre_point,e.symm_apply_apply]
  rfl

theorem support (he : MeasurePreserving e) (h : OnRay G y) (hf : FarBound G y)
    (ht : FullTrace G y T) :
    Carriers.OnCompact (Forward.halfspace (e y)) (relative (push e T)) :=
  (regular e h).halfspace (far e hf) (trace e he ht)

end Rays

end TensorOS
