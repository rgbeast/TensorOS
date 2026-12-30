module

public import TensorOS.PolarizedTrace

@[expose] public section

/-!
# The common coordinate and polarization actions

A time-space rotation of the events acts by its transpose on the
arguments of a Schwinger function. Acting on both at once therefore
leaves the value unchanged.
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : WightmanAxioms B)

def turnL (d : Axis) (s : ℝ) : Pol.Vec →ₗ[ℂ] Pol.Vec where
  toFun := Pol.turn d s
  map_add' u v := by
    funext j
    simp only [Pol.turn,Pol.changePlane,Pol.proj,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' a v := by
    funext j
    simp only [Pol.turn,Pol.changePlane,Pol.proj,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply]
    ring

lemma tilt_column (d : Axis) (s : ℝ) (i j : Fin 4) :
    liftMat (tilt d s) i j = turnL d (-s) (unitVec j) i := by
  rw [liftMat_apply,tilt_value]
  simpa only [TensorLabels.vector_id] using! turn_real d (-s) Frame.idLin j i

lemma polarize_tilt (d : Axis) (s : ℝ) : @polarize Tag r (tilt d s) = Fields.turn d (-s) := by
  have he : ((liftMat (tilt d s)) *ᵥ ·) = Pol.turn d (-s) := by
    funext v i
    have hv : ∑ j, v j • unitVec j = v := by
      funext k
      simp [Finset.sum_apply,unitVec]
    change _ = turnL d (-s) v i
    conv_rhs => rw [← hv,map_sum]
    simp only [mulVec,dotProduct,tilt_column,Finset.sum_apply,map_smul,Pi.smul_apply,
      smul_eq_mul,mul_comm]
  exact congrArg Fields.act he

lemma tilt_action (d : Axis) (s : ℝ) (x : Events n) :
    Forward.asFour n (move (tilt d s) 0 x) = d.rotate (Forward.asFour n x) s := by
  funext j
  rw [as_four,as_four,Function.comp_apply,move,add_zero,Boost.tilt_point]
  ext <;>
    simp [Axis.rotate,Axis.plane,Axis.turn,Function.comp_apply,four_apply,
      Boost.proj,Boost.axis,vecHead,vecTail,time,v3,Pairing.dot] <;> ring

def Invariant (h : WightmanAxioms B) (U : Mat) : Prop :=
  ∀ {n : ℕ} (u : Fin n → Args r) (x : Events n), Injective x →
    h.schwinger (polarize U ∘ u) (Forward.asFour n (move U 0 x)) =
      h.schwinger u (Forward.asFour n x)

lemma tilt_invariant (h : WightmanAxioms B) (d : Axis) (s : ℝ) :
    Invariant h (tilt d s) := by
  intro n u x hx
  rw [tilt_action,h.rotation d s _ (four_injective hx),polarize_tilt]
  simp only [comp_def,Fields.turn_sum,add_neg_cancel,Fields.turn_zero]

lemma one_invariant (h : WightmanAxioms B) : Invariant h 1 := by
  intro n u x _
  simp only [move_one,show (fun _ : Fin n => (0:Point)) = 0 from rfl,add_zero,comp_def,
    polarize_one]

theorem Invariant.mul {h : WightmanAxioms B} {U V : Mat} (a : Invariant h U) (b : Invariant h V)
    (hv : Rotation V) : Invariant h (U*V) := by
  intro n u x hx
  have he : move (U*V) 0 x = move U 0 (move V 0 x) := by
    funext j
    simp [move,mulVec_mulVec]
  have hh : polarize (U*V) ∘ u = polarize U ∘ (polarize V ∘ u) := by
    funext j
    exact (polarize_mul U V (u j)).symm
  rw [he,hh,a _ _ (move_clear hv _ hx),b _ _ hx]

end Reverse

end TensorOS
