module

public import TensorOS.Newton

@[expose] public section

/-!
# Real sampling times in the right half-plane

The greedy nodes are pulled back to a fixed compact interval. Distance
from the boundary of the disk is controlled by a polynomial in the
modulus and the reciprocal real part of the original time.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Metric

def disk := ball (0:ℂ) 1
def clock (w : ℂ) := (1+w)/(1-w)
def coord (z : ℂ) := (z-1)/(z+1)
def sample (k : ℕ) : ℝ := (1+node k)/(1-node k)

lemma clock_node (k : ℕ) : clock (a k) = (sample k : ℂ) := by
  simp [clock,sample,a]

lemma sample_mem (k : ℕ) : sample k ∈ Ico (1:ℝ) 2 := by
  have hp := (Hardy.node_mem k).1
  have h := (Hardy.node_mem k).2
  have hs : 0 < 1-node k := by linarith
  exact ⟨(le_div_iff₀ hs).mpr (by linarith),(div_lt_iff₀ hs).mpr (by linarith)⟩

lemma sample_pos (k : ℕ) : 0 < sample k := zero_lt_one.trans_le (sample_mem k).1

lemma clock_ne {w : ℂ} (hw : w ∈ disk) : 1-w ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  rw [disk,mem_ball_zero_iff,← he,norm_one] at hw
  exact lt_irrefl _ hw

lemma clock_mem {w : ℂ} (hw : w ∈ disk) : clock w ∈ right := by
  have hh := Complex.normSq_pos.mpr (clock_ne hw)
  have hw' := pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) (by decide : (2:ℕ) ≠ 0)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hw'
  change 0 < (clock w).re
  rw [clock,Complex.div_re]
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.add_im,Complex.sub_im,
    Complex.one_im,zero_add,zero_sub]
  rw [← add_div]
  apply div_pos _ hh
  nlinarith

lemma clock_diff : DifferentiableOn ℂ clock disk :=
  (differentiableOn_const _ |>.add differentiableOn_id).div
    ((differentiableOn_const _).sub differentiableOn_id) fun _ hw => clock_ne hw

lemma coord_ne {z : ℂ} (hz : z ∈ right) : z+1 ≠ 0 := by
  have hp : 0 < z.re := hz
  intro h
  have he := congrArg Complex.re h
  simp at he
  linarith

lemma coord_clock {w : ℂ} (hw : w ∈ disk) : coord (clock w) = w := by
  have he := clock_ne hw
  rw [coord,div_eq_iff (coord_ne (clock_mem hw))]
  unfold clock
  field_simp
  ring

lemma clock_coord {z : ℂ} (hz : z ∈ right) : clock (coord z) = z := by
  have he := coord_ne hz
  have hh : 1 - coord z ≠ 0 := by
    rw [coord,sub_ne_zero,ne_eq,eq_div_iff he]
    intro h
    apply one_ne_zero (α := ℂ)
    linear_combination h / 2
  rw [clock,div_eq_iff hh,coord]
  field_simp
  ring

lemma coord_diff : DifferentiableOn ℂ coord right :=
  (differentiableOn_id.sub (differentiableOn_const _)).div
    (differentiableOn_id.add (differentiableOn_const _)) fun _ hz => coord_ne hz

lemma coord_sq (z : ℂ) : ‖z+1‖^2 - ‖z-1‖^2 = 4*z.re := by
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma coord_mem {z : ℂ} (hz : z ∈ right) : coord z ∈ disk := by
  have hp : 0 < z.re := hz
  rw [disk,mem_ball_zero_iff,coord,norm_div,div_lt_one (norm_pos_iff.mpr (coord_ne hz))]
  nlinarith [coord_sq z,norm_nonneg (z+1),norm_nonneg (z-1)]

lemma coord_node (k : ℕ) : coord (sample k) = a k := by
  rw [← clock_node,coord_clock (a_mem k)]

lemma avoid_boundary {z : ℂ} (hz : z ∈ right) :
    (1 - decay ‖coord z‖)⁻¹ ≤ 2 + (1+‖z‖)^2 / z.re := by
  have hp : 0 < z.re := hz
  have hh := norm_pos_iff.mpr (coord_ne hz)
  have h0 : ‖coord z‖ < 1 := mem_ball_zero_iff.mp (coord_mem hz)
  unfold decay
  apply le_add_of_nonneg_of_le (by norm_num)
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - (1+‖coord z‖)/2),mul_comm _ (1-(1+‖coord z‖)/2),← mul_div_assoc,le_div_iff₀ hp]
  have h1 : ‖coord z‖ * ‖z+1‖ = ‖z-1‖ := by
    rw [coord,norm_div,div_mul_cancel₀ _ hh.ne']
  have h2 := coord_sq z
  rw [← h1,mul_pow] at h2
  have h3 : ‖z+1‖ ≤ 1+‖z‖ := by simpa [add_comm] using norm_add_le z (1:ℂ)
  calc
    _ ≤ (1 - (1+‖coord z‖)/2) * ‖z+1‖^2 := by
      nlinarith [mul_nonneg (sq_nonneg (1-‖coord z‖)) (sq_nonneg ‖z+1‖)]
    _ ≤ _ := by gcongr; linarith

end Newton

end TensorOS
