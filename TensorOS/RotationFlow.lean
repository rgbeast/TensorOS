module

public import TensorOS.BoostGenerator

@[expose] public section

/-!
# The Euclidean partner of the boost generator

The rotation with matrix tilt has time row (cos θ, sin θ d).
Its derivative is the difference of the same two shear generators
whose sum generates the physical boost.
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

def spin (d : Axis) (n : ℕ) := vertical d n - horizontal d n

lemma spin_apply (d : Axis) (x : Events n) (j : Fin n) :
    spin d n x j = time (proj d (x j)) - x j 0 • axis d := by
  change lift n (read d n x) j - drift d n (times n x) j = _
  rw [lift_apply,read_apply,drift_apply,times_apply]

lemma spin_sq (d : Axis) (x : Events n) (j : Fin n) :
    spin d n (spin d n x) j = time (-(x j 0)) - proj d (x j) • axis d := by
  rw [spin_apply,spin_apply,sub_eq_add_neg (time (proj d (x j))),proj_add,← neg_one_smul ℝ,
    proj_smul,proj_time,proj_smul,proj_axis]
  simp

lemma spin_cube (d : Axis) (x : Events n) :
    spin d n (spin d n (spin d n x)) = -spin d n x := by
  funext j
  rw [spin_apply,spin_sq,sub_eq_add_neg (time (-(x j 0))),proj_add,← neg_one_smul ℝ (proj d (x j) • axis d),
    proj_smul,proj_time,proj_smul,proj_axis,Pi.neg_apply,spin_apply]
  have ht (t : ℝ) : time (-t) = -time t := by funext i; by_cases hi : i = 0 <;> simp [time,hi]
  simp [ht,sub_eq_add_neg,add_comm]

def rotate (d : Axis) (n : ℕ) (s : ℝ) : Events n ≃L[ℝ] Events n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x k => tilt d s *ᵥ x k
    invFun := fun x k => (tilt d s)ᵀ *ᵥ x k
    left_inv := fun x => funext fun k => by
      simp only [mulVec_mulVec,(tilt_proper d s).1,one_mulVec]
    right_inv := fun x => funext fun k => by
      simp only [mulVec_mulVec,mul_eq_one_comm.mp (tilt_proper d s).1,one_mulVec]
    map_add' := fun x y => funext fun k => mulVec_add _ _ _
    map_smul' := fun c x => funext fun k => mulVec_smul (tilt d s) c (x k) }

lemma rotate_at (d : Axis) (s : ℝ) (x : Events n) (j : Fin n) :
    rotate d n s x j = tilt d s *ᵥ x j := rfl

lemma rotate_zero (d : Axis) (x : Events n) : rotate d n 0 x = x := by
  funext j; rw [rotate_at,tilt_zero,one_mulVec]

lemma inverse_cont (d : Axis) (x : Events n) :
    Continuous (fun s => (rotate d n s).symm x) := by
  refine continuous_pi fun k => continuous_pi fun j => ?_
  change Continuous fun s => ∑ i, tilt d s i j * x k i
  exact continuous_finsetSum _ (fun i _ => (tilt_continuous d i j).mul continuous_const)

set_option maxHeartbeats 800000 in
lemma tilt_point (d : Axis) (s : ℝ) (x : Point) :
    tilt d s *ᵥ x =
      x + (1 - Real.cos s) • (time (-(x 0)) - proj d x • axis d) +
        Real.sin s • (time (proj d x) - x 0 • axis d) := by
  funext j
  fin_cases j <;>
    simp [mulVec,dotProduct,Fin.sum_univ_four,tilt_value,Pol.turn,Pol.changePlane,Pol.proj,
      Pol.E0,Pol.E,vecHead,vecTail,unitVec,proj,axis,Pairing.dot,v3,time,-Complex.ofReal_sin,-Complex.ofReal_cos] <;>
    ring

theorem rotate_apply (d : Axis) (s : ℝ) (x : Events n) :
    rotate d n s x = x + (1 - Real.cos s) • spin d n (spin d n x) +
      Real.sin s • spin d n x := by
  funext j
  simp only [rotate_at,tilt_point,Pi.add_apply,Pi.smul_apply,spin_sq]
  rw [spin_apply]

theorem rotate_deriv (d : Axis) (s : ℝ) (x : Events n) :
    HasDerivAt (fun t => rotate d n t x) (rotate d n s (spin d n x)) s := by
  have hd := ((((Real.hasDerivAt_cos s).const_sub 1).smul_const
      (spin d n (spin d n x))).const_add x).add
    ((Real.hasDerivAt_sin s).smul_const (spin d n x))
  simp only [rotate_apply,spin_cube]
  convert hd using 1
  module

end Boost

end TensorOS
