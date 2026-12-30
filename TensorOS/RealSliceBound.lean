module

public import TensorOS.HalfDisk

@[expose] public section

/-!
# Propagation from a real slice into a complex ball
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Cross
open Metric
open Complex (I)
variable {C R B L : ℝ} {z : ℂ}
variable {ι : Type} [Fintype ι] {x : ι → ℝ} {w : ι → ℂ}
open Newton (asComplex disk)

def chord (w : ι → ℂ) (z : ℂ) (j : ι) := ((w j).re:ℂ) + z * 128 * (w j).im
def track (w : ι → ℂ) (s : ℝ) (j : ι) := (w j).re + s * 128 * (w j).im

omit [Fintype ι] in
lemma chord_real (w : ι → ℂ) (s : ℝ) : chord w s = asComplex (track w s) := by
  ext j
  all_goals simp [chord,track,asComplex]

omit [Fintype ι] in
lemma chord_target (w : ι → ℂ) : chord w (I*(↑((1:ℝ)/128) : ℂ)) = w := by
  funext j
  simp only [chord,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show I*(1/128)*128 = I by ring,mul_comm I,Complex.re_add_im]

omit [Fintype ι] in
lemma chord_diff (w : ι → ℂ) : Differentiable ℂ (chord w) :=
  differentiable_pi.mpr fun j => by unfold chord; fun_prop

lemma chord_mem (hw : ‖w‖ < R/256) (hz : z ∈ closedBall (0:ℂ) 1) :
    chord w z ∈ ball (0:ι → ℂ) R := by
  have hr : 0 < R := by linarith [norm_nonneg w]
  rw [mem_ball_zero_iff,pi_norm_lt_iff hr]
  intro j
  apply (norm_add_le _ _).trans_lt
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  have hi := (Complex.abs_im_le_norm (w j)).trans (norm_le_pi_norm w j)
  have he := (Complex.abs_re_le_norm (w j)).trans (norm_le_pi_norm w j)
  have ht := mul_le_mul (mem_closedBall_zero_iff.mp hz) hi (abs_nonneg _) zero_le_one
  linarith

lemma complex_norm (x : ι → ℝ) : ‖asComplex x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      (Complex.norm_real _).trans_le (norm_le_pi_norm x j)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
    (Complex.norm_real (x j)).symm.trans_le (norm_le_pi_norm (asComplex x) j)

/-- A real estimate and a global estimate control a smaller complex ball.
The loss does not depend on the number of complex variables. -/
theorem propagate {G : (ι → ℂ) → ℂ} (h : DifferentiableOn ℂ G (ball 0 R))
    (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hd : ∀ u : ι → ℝ, ‖u‖ < R → ‖G (asComplex u)‖ ≤ B)
    (hc : ∀ v : ι → ℂ, ‖v‖ < R → ‖G v‖ ≤ B * Real.exp L)
    (hw : ‖w‖ < R/256) : ‖G w‖ ≤ B * Real.exp (L/64) := by
  have he := h.comp (chord_diff w).differentiableOn (fun _ hz => chord_mem hw hz)
  have hd' (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) (hi : z.im = 0) :
      ‖(G ∘ chord w) z‖ ≤ B := by
    have hr : z = z.re := by apply Complex.ext <;> simp [hi]
    have hm := mem_ball_zero_iff.mp (chord_mem hw hz)
    rw [Function.comp_apply,hr,chord_real]
    apply hd
    rwa [hr,chord_real,complex_norm] at hm
  have h' := two_constants he hb hl hd'
    (fun z hz => hc _ (mem_ball_zero_iff.mp (chord_mem hw hz)))
    (by norm_num : 0 ≤ (1:ℝ)/128) (by norm_num)
  rwa [Function.comp_apply,chord_target,show 2*(1/128)*L = L/64 by ring] at h'

end Cross

end TensorOS
