module

public import TensorOS.ComplexRotation

@[expose] public section

/-!
# A holomorphic path to every Poincaré frame

We vary rapidity and the time translation together, holding a spatial
rotation and spatial translation fixed. On the real axis the path
preserves the forward tube. The imaginary axis gives Euclidean motions
after conjugation by the Wick factors. This includes pure translations.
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
open Wightman.Multiplet (multiplier multiplier_apply)
open TensorLabels (vector vector_mul vector_boost)
open Complex (I)

lemma Spatial.wick_column {k : Last.Proper} (h : Spatial k) (j : Fin 4) :
    Pol.wick (vector k (unitVec j)) = multiplier j • vector k (unitVec j) := by
  funext i
  rw [multiplier_apply, Pi.smul_apply, smul_eq_mul, vector_entry]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0 <;> simp [spatial_row h, hj]
  by_cases hj : j = 0
  · subst j
    simp [spatial_column h, hi]
  simp [multiplier, hi, hj]

lemma lor_smul (d : Axis) (z c : ℂ) (v : Pol.Vec) :
    Pol.lor d z (c • v) = c • Pol.lor d z v := by
  funext i
  simp only [Pol.lor, Pol.changePlane, Pol.proj_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma turn_real (d : Axis) (t : ℝ) (k : Last.Proper) (j i : Fin 4) :
    let x := Pol.turn d t (vector k (unitVec j)) i
    (x.re : ℂ) = x := by
  have he : Pol.adj (vector k (unitVec j)) = vector k (unitVec j) :=
    funext (fun i => TensorLabels.column_real k j i)
  have hh := Pol.turn_adjoint d (vector k (unitVec j)) t
  rw [he] at hh
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp (congrFun hh i)).symm

/-- Data of a path indexed by a dimensionless complex parameter. -/
structure Orbit where
  axis : Axis
  rapidity : ℝ
  spatial : Last.Proper
  fixed : Spatial spatial
  offset : H4

namespace Orbit
variable (p : Orbit)

def linear (z : ℂ) : CMat := Matrix.of fun i j =>
  Pol.lor p.axis (z * (p.rapidity : ℂ)) (vector p.spatial (unitVec j)) i

def displacement (z : ℂ) (i : Fin 4) : ℂ :=
  (if i = 0 then z else 1) * (front p.offset i : ℂ)

def frame (s : ℝ) : Frame :=
  ⟨Frame.mulLin (axisBoost p.axis (s*p.rapidity)) p.spatial,
    front.symm (fun i => (if i = 0 then s else 1) * front p.offset i)⟩

def rotation (s : ℝ) : Mat := Matrix.of fun i j =>
  (Pol.turn p.axis (s * p.rapidity) (vector p.spatial (unitVec j)) i).re

def translation (s : ℝ) (i : Fin 4) : ℝ :=
  (if i = 0 then s else 1) * front p.offset i

theorem endpoint (g : Frame) : ∃ p : Orbit, p.frame 1 = g := by
  obtain ⟨d,t,k,hk,he⟩ := spatial_factor g.lin
  refine ⟨⟨d,t,k,hk,g.offset⟩, ?_⟩
  simp [frame, he]

lemma entire : Entire p.linear := by
  intro i j
  exact (Pol.lor_diff p.axis (vector p.spatial (unitVec j)) i).comp
    (differentiable_id.mul (differentiable_const (p.rapidity : ℂ)))

lemma linear_real (s : ℝ) : p.linear s = liftMat (matrix (p.frame s).lin) := by
  ext i j
  rw [liftMat_apply, ← vector_entry]
  change Pol.lor _ _ _ i = vector (Frame.mulLin _ _) _ i
  rw [vector_mul, axisBoost, vector_boost, ← Complex.ofReal_mul, Pol.real_lor]

lemma displacement_real (s : ℝ) (i : Fin 4) :
    p.displacement s i = (front (p.frame s).offset i : ℂ) := by
  simp [frame, displacement, apply_ite Complex.ofReal]

lemma linear_imag (s : ℝ) (i j : Fin 4) :
    p.linear (s * I) i j * multiplier j = multiplier i * (p.rotation s i j : ℂ) := by
  change Pol.lor p.axis _ _ i * multiplier j =
    multiplier i * ((Pol.turn p.axis (s * p.rapidity) _ i).re : ℂ)
  rw [turn_real, ← multiplier_apply, ← Pol.wick_turn, p.fixed.wick_column, lor_smul,
      Pi.smul_apply, smul_eq_mul, mul_comm (multiplier j), Complex.ofReal_mul, mul_right_comm (s:ℂ) I]

lemma rotation_proper (s : ℝ) : Rotation (p.rotation s) := by
  have h := p.entire.special (fun t => by rw [p.linear_real]; exact special_real _)
  exact (h (s * I)).rotation (conjugate_eq.mpr (p.linear_imag s))

lemma displacement_imag (s : ℝ) (i : Fin 4) :
    p.displacement (s * I) i = multiplier i * (p.translation s i : ℂ) := by
  by_cases hi : i = 0 <;> simp [displacement, translation, multiplier, hi, mul_comm, mul_assoc]

end Orbit
end TensorOS
