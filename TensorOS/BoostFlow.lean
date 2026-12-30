module

public import TensorOS.BoostGenerator

@[expose] public section

/-!
# Rapidity gives the linear flow of the boost generator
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

lemma change_at (b : Space3) (x : Events n) (j : Fin n) :
    change b n x j = homogeneous (Frame.boostAt b) (x j) := rfl

lemma coordinate_at (b : Space3) (x : Events n) (j : Fin n) :
    (change b n x j 0,v3 (change b n x j)) = boost b (x j 0,v3 (x j)) :=
  coordinate b (x j)

lemma change_inv (b : Space3) (x : Events n) : (change b n).symm x = change (-b) n x := by
  apply (change b n).injective
  rw [(change b n).apply_symm_apply]
  funext j
  have he := coordinate_at b (change (-b) n x) j
  rw [coordinate_at (-b) x] at he
  have e : boost b (boost (-b) (x j 0, v3 (x j))) = (x j 0,v3 (x j)) :=
    (frame b).right _
  rw [e] at he
  exact point_ext (congrArg Prod.fst he.symm) (congrArg Prod.snd he.symm)

def path (d : Axis) (n : ℕ) (s : ℝ) := change (d.param s) n

lemma inverse_path (d : Axis) (s : ℝ) (x : Events n) :
    (path d n s).symm x = path d n (-s) x := by
  rw [path,change_inv,path,show d.param (-s) = -d.param s by simp [Axis.param]]

lemma path_zero (d : Axis) (x : Events n) : path d n 0 x = x := by
  funext j
  have he := coordinate_at (d.param 0) x j
  have hz : d.param 0 = 0 := by simp [Axis.param]
  rw [show boost (d.param 0) (x j 0, v3 (x j)) = _ by rw [hz,zero_boost]] at he
  exact point_ext (congrArg Prod.fst he) (congrArg Prod.snd he)

lemma generator_sq (d : Axis) (x : Events n) (j : Fin n) :
    generator d n (generator d n x) j = time (x j 0) + proj d (x j) • axis d := by
  rw [generator_apply,generator_apply,proj_add,proj_time,proj_smul,proj_axis]
  simp

lemma generator_cube (d : Axis) (x : Events n) :
    generator d n (generator d n (generator d n x)) = generator d n x := by
  funext j
  rw [generator_apply,generator_sq,proj_add,proj_time,proj_smul,proj_axis,generator_apply]
  simp

theorem path_apply (d : Axis) (s : ℝ) (x : Events n) :
    path d n s x = x + (Real.cosh s - 1) • generator d n (generator d n x) +
      Real.sinh s • generator d n x := by
  funext j
  have ht := congrArg Prod.fst (coordinate_at (d.param s) x j)
  have hv := congrArg Prod.snd (coordinate_at (d.param s) x j)
  rw [d.boost_time] at ht
  rw [d.boost_space] at hv
  dsimp only at ht hv
  simp only [path,Pi.add_apply,Pi.smul_apply,generator_sq]
  rw [generator_apply]
  apply point_ext
  · simp [ht,proj]
    ring
  rw [hv]
  simp only [v3_add,v3_time,v3_smul,axis_v3,zero_add,
    smul_smul,add_smul,proj,add_assoc]

theorem path_deriv (d : Axis) (s : ℝ) (x : Events n) :
    HasDerivAt (fun t => path d n t x) (path d n s (generator d n x)) s := by
  have hd := ((((Real.hasDerivAt_cosh s).sub_const 1).smul_const
      (generator d n (generator d n x))).const_add x).add
    ((Real.hasDerivAt_sinh s).smul_const (generator d n x))
  simp only [path_apply,generator_cube]
  convert hd using 1
  module

theorem path_continuous (d : Axis) (x : Events n) :
    Continuous (fun t => (path d n t).symm x) := by
  simp only [inverse_path]
  exact (continuous_iff_continuousAt.mpr fun s => (path_deriv d s x).continuousAt).comp
    continuous_neg

lemma pull_deriv (d : Axis) (W : Test n →L[ℂ] ℂ) (f : Test n) (s : ℝ) :
    HasDerivAt (fun t => W (changeVariables (path d n t) f))
      (W (Flow.rate (generator d n) (changeVariables (path d n s) f))) s :=
  Flow.pull W _ _ (path_continuous d) (path_deriv d) f s

end Boost

end TensorOS
