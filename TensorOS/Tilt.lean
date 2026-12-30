module

public import TensorOS.Exchange

@[expose] public section

/-!
# Tilting a real spacelike vector into the forward tube

The boost convention fixes the sign. The Euclidean angle is minus t,
so the imaginary time component after conjugation equals the positive
sine of t times the spatial projection.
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
open Wightman.Multiplet (multiplier)
open Pairing (dot)
open Forward (point imagPart)
variable {n : ℕ}

def tiltOrbit (d : Axis) : Orbit := ⟨d,1,Frame.idLin,rfl,0⟩

def tilt (d : Axis) (t : ℝ) := (tiltOrbit d).rotation (-t)

theorem tilt_proper (d : Axis) (t : ℝ) : Rotation (tilt d t) := (tiltOrbit d).rotation_proper _

lemma tilt_value (d : Axis) (t : ℝ) (i j : Fin 4) :
    tilt d t i j = (Pol.turn d (-t) (unitVec j) i).re := by
  simp only [tilt, Orbit.rotation, tiltOrbit, Matrix.of_apply, mul_one, TensorLabels.vector_id]

@[simp] lemma tilt_zero (d : Axis) : tilt d 0 = 1 := by
  ext i j
  simp [tilt_value,Pol.turn_zero,unitVec,Matrix.one_apply,apply_ite Complex.re]

lemma tilt_continuous (d : Axis) (i j : Fin 4) : Continuous (fun t => tilt d t i j) := by
  simp only [tilt_value,Pol.turn,Pol.changePlane,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma complexMatrix_one : complexMatrix 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [complexMatrix, mul_inv_cancel₀ (multiplier_ne _)]
  simp [complexMatrix,Matrix.one_apply,h]

lemma rotateC_one (z : ComplexPoints n) : rotateC 1 n z = z := by
  funext k
  change complexMatrix 1 *ᵥ z k = _
  rw [complexMatrix_one,one_mulVec]

lemma tilt_action_continuous (d : Axis) (z : ComplexPoints n) :
    Continuous (fun t => rotateC (tilt d t) n z) := by
  refine continuous_pi fun k => continuous_pi fun i => ?_
  simp only [rotateC_apply]
  apply continuous_finsetSum
  intro j _
  have h := tilt_continuous d i j
  fun_prop

def v3 (x : Point) : Space3 := (x 1,x 2,x 3)

lemma v3_dot (x : Point) : dot (v3 x) (v3 x) = spaceSq x := by
  simp [dot,v3,spaceSq,Fin.sum_univ_three,pow_two]

lemma spacelike_axis {x : Point} (h : 0 < square x) :
    ∃ d : Axis, 0 < dot d.e (v3 x) ∧ (x 0)^2 < (dot d.e (v3 x))^2 := by
  let R := √(spaceSq x)
  have ht : (x 0)^2 < spaceSq x := by unfold square at h; linarith
  have hs := (sq_nonneg _).trans_lt ht
  have hr : 0 < R := Real.sqrt_pos.mpr hs
  have he : R^2 = spaceSq x := Real.sq_sqrt hs.le
  let d : Axis := ⟨R⁻¹ • v3 x,by
    rw [dot_scal,dot_scale',v3_dot,← he]
    field_simp⟩
  have hd : dot d.e (v3 x) = R := by
    change dot (R⁻¹ • v3 x) _ = _
    rw [dot_scal,v3_dot,← he]
    field_simp
  exact ⟨d, hd.symm ▸ hr, by rw [hd,he];exact ht⟩

def imagAction (U : Mat) (x : Point) : Point :=
  fun i => ((complexMatrix U *ᵥ fun j => (x j : ℂ)) i).im

lemma imag_time (U : Mat) (x : Point) :
    imagAction U x 0 = U 0 1*x 1 + U 0 2*x 2 + U 0 3*x 3 := by
  simp [imagAction,mulVec,dotProduct,Fin.sum_univ_four,complexMatrix,multiplier]

lemma imag_space (U : Mat) (x : Point) (j : Fin 3) :
    imagAction U x j.succ = -U j.succ 0 * x 0 := by
  simp [imagAction,mulVec,dotProduct,Fin.sum_univ_four,complexMatrix,multiplier]

lemma tilt_time (d : Axis) (t : ℝ) (x : Point) :
    imagAction (tilt d t) x 0 = Real.sin t * dot d.e (v3 x) := by
  rw [imag_time]
  simp [tilt_value,Pol.turn,Pol.changePlane,Pol.proj,Pol.E0,Pol.E,vecHead,vecTail,unitVec,-Complex.ofReal_sin,v3,dot]
  ring

lemma tilt_spatial (d : Axis) (t : ℝ) (x : Point) :
    spaceSq (imagAction (tilt d t) x) = (Real.sin t)^2 * (x 0)^2 := by
  unfold spaceSq
  simp_rw [imag_space]
  rw [Fin.sum_univ_three]
  simp [tilt_value,Pol.turn,Pol.changePlane,Pol.proj,Pol.E0,Pol.E,vecHead,vecTail,unitVec,-Complex.ofReal_sin]
  have hu := d.unit
  unfold dot at hu
  linear_combination (Real.sin t)^2 * (x 0)^2 * hu

theorem tilt_spacelike {x : Point} (h : 0 < square x) :
    ∃ d : Axis, ∀ t ∈ Ioo (0 : ℝ) π, Timelike (imagAction (tilt d t) x) := by
  obtain ⟨d,hd,he⟩ := spacelike_axis h
  refine ⟨d,fun t ht => ?_⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [Timelike,square,tilt_time,tilt_spatial,mul_pow]
  exact ⟨mul_pos hs hd, by linarith [mul_lt_mul_of_pos_left he (sq_pos_of_pos hs)]⟩

lemma imag_gap (U : Mat) (x y : Events n) (j k : Fin n) (he : y j = y k) :
    imagPart (rotateC U n (point x y)) j - imagPart (rotateC U n (point x y)) k =
      imagAction U (x j - x k) := by
  have h : point x y j - point x y k = fun i => ((x j - x k) i : ℂ) := by
    funext i
    simp [point, he]
  funext i
  change ((complexMatrix U *ᵥ point x y j) i).im -
    ((complexMatrix U *ᵥ point x y k) i).im = _
  rw [← Complex.sub_im, ← Pi.sub_apply, ← mulVec_sub, h]
  rfl

end TensorOS
