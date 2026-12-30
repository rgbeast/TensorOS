module

public import TensorOS.SectorPoints

@[expose] public section

/-!
# Translation-independent spacing and size bounds for the two diagonal kernels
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
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}

def double (x : Events n) := Fin.append (theta (rise x)) (rise x)

lemma reflect_spacing (hx : Spacing x δ) : Spacing (theta x) δ := by
  refine ⟨hx.pos,hx.le_one,fun i j hij => ?_⟩
  change δ ≤ ‖reflect (x i) - reflect (x j)‖
  rw [← map_sub,reflect_norm]
  exact hx.pair _ _ hij

lemma rise_spacing (hx : Spacing x δ) : Spacing (rise x) δ := by
  refine ⟨hx.pos,hx.le_one,fun i j hij => ?_⟩
  simp only [rise,Pi.add_apply,add_sub_add_right_eq_sub]
  exact hx.pair _ _ hij

lemma cross_spacing (x : Events n) (i j : Fin n) : 1 ≤ ‖theta (rise x) i - rise x j‖ := by
  apply le_trans _ (norm_le_pi_norm _ 0)
  rw [Real.norm_eq_abs]
  change 1 ≤ |-rise x i 0 - rise x j 0|
  exact (show 1 ≤ -(-rise x i 0 - rise x j 0) by linarith [rise_time x i,rise_time x j]).trans
    (neg_le_abs _)

lemma double_spacing (hx : Spacing x δ) : Spacing (double x) δ := by
  refine ⟨hx.pos,hx.le_one,fun i j hij => ?_⟩
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [double,Fin.append_left,Fin.append_right]
  · exact (reflect_spacing (rise_spacing hx)).pair _ _ (mt (congrArg _) hij)
  · exact hx.le_one.trans (cross_spacing _ _ _)
  · rw [norm_sub_rev]
    exact hx.le_one.trans (cross_spacing _ _ _)
  · exact (rise_spacing hx).pair _ _ (mt (congrArg _) hij)

lemma blocks_spacing {t : Point} (hz : Spacing (slide x y t) δ) : Spacing x δ ∧ Spacing y δ := by
  refine ⟨⟨hz.pos,hz.le_one,fun i j hij => ?_⟩,⟨hz.pos,hz.le_one,fun i j hij => ?_⟩⟩
  · simpa only [slide,Fin.append_left] using
      hz.pair (i.castAdd m) (j.castAdd m) (by simpa)
  · simpa only [slide,Fin.append_right,Pi.add_apply,add_sub_add_right_eq_sub] using
      hz.pair (i.natAdd n) (j.natAdd n) (by simpa)

lemma blocks_norm (x : Events n) (y : Events m) :
    ‖x‖ ≤ ‖Fin.append x y‖ ∧ ‖y‖ ≤ ‖Fin.append x y‖ := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Fin.append_left] using norm_le_pi_norm (Fin.append x y) (i.castAdd m)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Fin.append_right] using norm_le_pi_norm (Fin.append x y) (i.natAdd n)

lemma rise_norm (x : Events n) (k : Fin n) : ‖rise x k‖ ≤ 2*‖x‖ + 1 := by
  have hp : 0 ≤ height x := by unfold height; positivity
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_le_pi_norm x k) ((time_norm _).trans_eq (abs_of_nonneg hp))).trans
  unfold height
  linarith

lemma double_norm (x : Events n) : ‖double x‖ ≤ 2*‖x‖ + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*‖x‖ + 1)).mpr
  intro k
  cases k using Fin.addCases <;>
    simp only [double,Fin.append_left,Fin.append_right,theta,Function.comp_apply,reflect_norm] <;>
    apply rise_norm

lemma near_norm (x : Events n) (y : Events m) (t : Point)
    (hc : ‖t‖ ≤ 2*t 0) (ht : t 0 ≤ height x + height y) :
    1 + ‖slide x y t‖ ≤ 5 * (1 + ‖Fin.append x y‖) := by
  have ⟨hx,hy⟩ := blocks_norm x y
  unfold height at ht
  rw [add_comm,← le_sub_iff_add_le]
  apply (pi_norm_le_iff_of_nonneg (by linarith [norm_nonneg x])).mpr
  intro k
  cases k using Fin.addCases with
  | left i =>
    rw [slide,Fin.append_left]
    linarith [norm_le_pi_norm x i,norm_nonneg x]
  | right j =>
    rw [slide,Fin.append_right,Pi.add_apply]
    linarith [norm_add_le (y j) t,norm_le_pi_norm y j]

end Reverse

end TensorOS
