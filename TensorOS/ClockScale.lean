module

public import TensorOS.WardTransport

@[expose] public section

/-!
# Rescaling the time axis and conjugating its rotation generator

For a nonzero real scale q the time coordinate becomes u + q x₀.
Multiplication by q removes the denominator in the inverse
transformation. This leaves a polynomial of degree two in q.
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
open MeasureTheory JointVacuum
open Boost
open Complex (I)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
  {B : ComponentData.Kernels r} {f : Test n} {u : Times n} {d : Axis}
namespace Ward
variable {q : ℝ}

def zoom (q : ℝ) (n : ℕ) : Events n →L[ℝ] Events n :=
  ContinuousLinearMap.id ℝ _ + (q - 1) • (lift n).comp (times n)

lemma zoom_apply (q : ℝ) (x : Events n) :
    zoom q n x = x + (q - 1) • lift n (times n x) := rfl

lemma times_zoom (q : ℝ) (x : Events n) : times n (zoom q n x) = q • times n x := by
  rw [zoom_apply,map_add,_root_.map_smul,times_lift]
  module

lemma zoom_inv {p : ℝ} (h : p*q = 1) (x : Events n) : zoom p n (zoom q n x) = x := by
  rw [zoom_apply,times_zoom,_root_.map_smul,zoom_apply]
  rw [smul_smul,add_assoc x,← add_smul]
  rw [show q-1+(p-1)*q = 0 by linarith,zero_smul,add_zero]

def scale (hq : q ≠ 0) (n : ℕ) : Events n ≃L[ℝ] Events n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := zoom q n
    invFun := zoom q⁻¹ n
    left_inv := zoom_inv (inv_mul_cancel₀ hq)
    right_inv := zoom_inv (mul_inv_cancel₀ hq)
    map_add' := map_add _
    map_smul' := _root_.map_smul _ }

lemma scaled_config (hq : q ≠ 0) (x : Events n) (u : Times n) :
    scale hq n x + lift n u = Sites.config x (u + q • times n x) := by
  change zoom q n x + _ = _
  rw [zoom_apply]
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,lift_apply,Sites.config,Sites.spatial,times_apply,
    smul_eq_mul,time_add,time_mul]
  module

lemma scaled_time (hq : q ≠ 0) (x : Events n) (u : Times n) :
    times n (scale hq n x + lift n u) = u + q • times n x := by
  change times _ (zoom _ _ _ + _) = _
  rw [map_add,times_lift,times_zoom,add_comm]

lemma scaled_read (hq : q ≠ 0) (x : Events n) (d : Axis) (u : Times n) :
    read d n (scale hq n x + lift n u) = read d n x := by
  change read d n (zoom q n x + _) = _
  simp [zoom_apply]

lemma zoom_lift (q : ℝ) (u : Times n) : zoom q n (lift n u) = q • lift n u := by
  rw [zoom_apply,times_lift]
  module

lemma zoom_drift (q : ℝ) (d : Axis) (u : Times n) :
    zoom q n (drift d n u) = drift d n u := by simp [zoom_apply]

theorem conjugate (hq : q ≠ 0) (x : Events n) (d : Axis) (u : Times n) :
    q • (scale hq n).symm (spin d n (scale hq n x + lift n u)) =
      vertical d n x - q^2 • horizontal d n x - q • drift d n u := by
  change q • zoom q⁻¹ n _ = _
  simp only [spin,vertical,horizontal,_root_.sub_apply,ContinuousLinearMap.comp_apply,
    scaled_read,scaled_time,map_sub,zoom_lift,zoom_drift]
  rw [map_add (drift d n),_root_.map_smul]
  rw [smul_sub,smul_smul,mul_inv_cancel₀ hq,one_smul]
  module

def shift (b : Events n) (f : Test n) : Test n := LineDeriv.lineDerivOpCLM ℂ _ b f

lemma shift_apply (b : Events n) (x : Events n) : shift b f x = fderiv ℝ f x b := by
  rw [shift,LineDeriv.lineDerivOpCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]

lemma shift_support (b : Events n) (f : Test n) : tsupport ⇑(shift b f) ⊆ tsupport ⇑f := by
  apply Subset.trans _ (SchwartzMap.tsupport_fderivCLM_subset ℝ f)
  apply closure_mono
  intro x hx
  contrapose! hx
  rw [notMem_support] at *
  rw [shift_apply,← SchwartzMap.fderivCLM_apply ℝ,hx]
  rfl

end Ward

end TensorOS
