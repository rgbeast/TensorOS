module

public import TensorOS.LinearFlow

@[expose] public section

/-!
# The generator in time-first coordinates

It splits into two square-zero shear generators. The first replaces the
time coordinate by a spatial projection. The second replaces the
component along the given spatial axis by the time coordinate.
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
open Pairing (dot)
open Chronos (ticks)

def axis (d : Axis) : Point := ![0,d.e.1,d.e.2.1,d.e.2.2]
def proj (d : Axis) (x : Point) := dot d.e (v3 x)

@[simp] lemma axis_zero (d : Axis) : axis d 0 = 0 := rfl
@[simp] lemma axis_v3 (d : Axis) : v3 (axis d) = d.e := rfl
@[simp] lemma proj_axis (d : Axis) : proj d (axis d) = 1 := d.unit

lemma v3_add (x y : Point) : v3 (x+y) = v3 x + v3 y := rfl
lemma v3_smul (c : ℝ) (x : Point) : v3 (c • x) = c • v3 x := rfl
lemma v3_time (r : ℝ) : v3 (time r) = 0 := rfl

lemma proj_add (d : Axis) (x y : Point) : proj d (x+y) = proj d x + proj d y :=
  dot_add' d.e (v3 x) (v3 y)

lemma proj_smul (d : Axis) (c : ℝ) (x : Point) : proj d (c • x) = c * proj d x :=
  dot_scale' (v3 x) d.e c

@[simp] lemma proj_time (d : Axis) (r : ℝ) : proj d (time r) = 0 := by
  simp [proj,v3_time,dot]

lemma point_ext {x y : Point} (ht : x 0 = y 0) (hs : v3 x = v3 y) : x = y := by
  simp only [v3,Prod.mk.injEq] at hs
  funext k
  fin_cases k
  · exact ht
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

abbrev Times (n : ℕ) := Fin n → ℝ

def read (d : Axis) (n : ℕ) : Events n →L[ℝ] Times n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x j => proj d (x j)
    map_add' := fun _ _ => funext fun _ => proj_add _ _ _
    map_smul' := fun _ _ => funext fun _ => proj_smul _ _ _ }

def drift (d : Axis) (n : ℕ) : Times n →L[ℝ] Events n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u j => u j • axis d
    map_add' := fun _ _ => funext fun _ => add_smul _ _ _
    map_smul' := fun _ _ => funext fun _ => mul_smul _ _ _ }

def lift (n : ℕ) : Times n →L[ℝ] Events n :=
  LinearMap.toContinuousLinearMap {
    toFun := up
    map_add' := Chronos.up_add
    map_smul' := Chronos.up_smul }

def times (n : ℕ) : Events n →L[ℝ] Times n :=
  LinearMap.toContinuousLinearMap {
    toFun := ticks
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma read_apply (d : Axis) (x : Events n) (j : Fin n) :
    read d n x j = proj d (x j) := rfl
lemma drift_apply (d : Axis) (u : Times n) (j : Fin n) :
    drift d n u j = u j • axis d := rfl
lemma lift_apply (u : Times n) (j : Fin n) : lift n u j = time (u j) :=
  Chronos.up_apply _ _
lemma times_apply (x : Events n) (j : Fin n) : times n x j = x j 0 := rfl

@[simp] lemma read_drift (d : Axis) (u : Times n) : read d n (drift d n u) = u := by
  funext j; rw [read_apply,drift_apply,proj_smul,proj_axis,mul_one]

@[simp] lemma times_drift (d : Axis) (u : Times n) : times n (drift d n u) = 0 := by
  funext j; simp [times_apply,drift_apply]

@[simp] lemma read_lift (d : Axis) (u : Times n) : read d n (lift n u) = 0 := by
  funext j; simp [read_apply,lift_apply]

@[simp] lemma times_lift (u : Times n) : times n (lift n u) = u := rfl

def vertical (d : Axis) (n : ℕ) := (lift n).comp (read d n)
def horizontal (d : Axis) (n : ℕ) := (drift d n).comp (times n)
def generator (d : Axis) (n : ℕ) := vertical d n + horizontal d n

lemma generator_apply (d : Axis) (x : Events n) (j : Fin n) :
    generator d n x j = time (proj d (x j)) + x j 0 • axis d := by
  simp only [generator,vertical,horizontal,_root_.add_apply,
    ContinuousLinearMap.comp_apply,Pi.add_apply,lift_apply,drift_apply,read_apply,times_apply]

end Boost

end TensorOS
