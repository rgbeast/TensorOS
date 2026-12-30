module

public import TensorOS.HalfPlane

@[expose] public section

/-!
# Extracting inverse powers of a real modulation frequency

A positive shift by a half-period flips the phase of a plane wave.
If Fⱼ corresponds to j differences of the unmodulated envelope,
the shift identity turns a Cauchy estimate into one gain per step.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Oscillation
open Metric
variable {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {B h d U r : ℝ} {M : ℕ}

lemma inner_ball {z : ℂ} (hz : r+d < z.re) :
    closedBall z d ⊆ {w : ℂ | r < w.re} := by
  intro w hw
  have he : (z-w).re ≤ d := (Complex.re_le_norm _).trans (by
    rw [← dist_eq_norm,dist_comm];exact mem_closedBall.mp hw)
  rw [Complex.sub_re] at he
  exact show r < w.re by linarith

lemma increment (hg : DifferentiableOn ℂ g right) (hr : 0 ≤ r) (hd : 0 < d)
    (hb : ∀ z : ℂ, r < z.re → ‖g z‖ ≤ B) (hh : 0 ≤ h) {z : ℂ} (hz : r+d < z.re) :
    ‖g (z + h) - g z‖ ≤ B / d * h := by
  let V := {w : ℂ | r+d < w.re}
  have hc : Convex ℝ V := convex_halfSpace_gt Complex.reLm.isLinear _
  have hi : V ⊆ right := fun _ hu => lt_trans (by positivity : 0 < r+d) hu
  have ha (w) (hw : w ∈ V) : DifferentiableAt ℂ g w :=
    hg.differentiableAt (right_open.mem_nhds (hi hw))
  have hu (w) (hw : w ∈ V) : ‖deriv g w‖ ≤ B/d := by
    have hs := inner_ball (z := w) (r := r) (d := d) hw
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
      (hg.diffContOnCl_ball (fun _ hm => hr.trans_lt (hs hm)))
      (fun _ hm => hb _ (hs (sphere_subset_closedBall hm)))
  have he : z + h ∈ V := by
    change r+d < (z+h).re
    rw [Complex.add_re,Complex.ofReal_re];linarith
  simpa [Real.norm_of_nonneg hh,abs_of_nonneg hh] using
    hc.norm_image_sub_le_of_norm_deriv_le ha hu hz he

def Step (F : ℕ → ℂ → ℂ) (h : ℝ) (M : ℕ) :=
  ∀ j < M, ∀ t : ℝ, 0 < t → F (j+1) t = -F j (t+h) - F j t

structure Estimates (F : ℕ → ℂ → ℂ) (h B U : ℝ) (M : ℕ) : Prop where
  holomorphic : ∀ j ≤ M, DifferentiableOn ℂ (F j) right
  bound : ∀ j ≤ M, ∀ z ∈ right, ‖F j z‖ ≤ B * U^j
  relation : Step F h M

theorem Estimates.shift (hf : Estimates F h B U M) (hh : 0 ≤ h) {j : ℕ} (hj : j < M)
    {z : ℂ} (hz : z ∈ right) : F (j+1) z = -F j (z+h) - F j z := by
  have hm : MapsTo (fun w : ℂ => w + h) right right := by
    intro w hw
    change 0 < (w+h).re
    change 0 < w.re at hw
    rw [Complex.add_re,Complex.ofReal_re];linarith
  have hd := hf.holomorphic j hj.le
  have hg : DifferentiableOn ℂ (fun w => -F j (w+h) - F j w) right :=
    (hd.comp (differentiableOn_id.add (differentiableOn_const _)) hm).neg.sub hd
  exact right_unique (hf.holomorphic _ hj) hg (hf.relation j hj) hz

lemma gain {u v w : ℂ} (he : w = -v-u) {A C : ℝ} (hw : ‖w‖ ≤ A)
    (hd : ‖v-u‖ ≤ C) : ‖u‖ ≤ A+C := by
  have ht := (norm_add_le w (v-u)).trans (add_le_add hw hd)
  rw [he,show -v-u+(v-u) = -(2*u) by ring,norm_neg,norm_mul] at ht
  norm_num at ht
  linarith [norm_nonneg u]

lemma Estimates.iterate (hf : Estimates F h B U M) (hh : 0 ≤ h)
    (hd : 0 < d) (m j : ℕ) (hj : j+m ≤ M) (z : ℂ) (hz : m*d < z.re) :
    ‖F j z‖ ≤ B * U^j * (U + h/d)^m := by
  induction m generalizing z j with
  | zero =>
    rw [pow_zero,mul_one]
    rw [Nat.cast_zero,zero_mul] at hz
    exact hf.bound _ hj _ hz
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hz
    have hr : 0 ≤ m*d := by positivity
    have he := ih (j+1) (by omega) z (by linarith)
    have hs := increment (hf.holomorphic j (by omega)) hr hd
      (ih j (by omega)) hh hz
    have ht := hf.shift hh (show j < M by omega) (z := z) (show 0 < z.re by linarith)
    apply (gain ht he hs).trans_eq
    rw [pow_succ,pow_succ]
    ring

theorem Estimates.decay (hf : Estimates F h B U M) (hh : 0 ≤ h)
    (hd : 0 < d) {z : ℂ} (hz : M*d < z.re) :
    ‖F 0 z‖ ≤ B * (U + h/d)^M := by
  simpa using hf.iterate hh hd M 0 (by simp) z hz

end Oscillation

end TensorOS
