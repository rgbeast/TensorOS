module

public import TensorOS.DiskKernel

@[expose] public section

/-!
# A holomorphic path from imaginary sample parameters to the point one

The image of the closed disk stays inside an arbitrarily narrow
horizontal strip. The path is the logarithm of a rotated Cayley map.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace DiskGram
open Metric Newton
open Complex (I)

lemma imaginary_clock {w : ℂ} (hw : w ∈ disk) (he : w.re = 0) :
    (Complex.log (clock w)).re = 0 := by
  have hn : ‖1+w‖ = ‖1-w‖ := by
    rw [← Complex.norm_conj (1+w)]
    congr 1
    apply Complex.ext <;> simp [he]
  rw [Complex.log_re,clock,norm_div,hn,div_self (norm_ne_zero_iff.mpr (clock_ne hw)),Real.log_one]

structure Narrow (δ : ℝ) where
  path : ℂ → ℂ
  stop : ℂ
  inside : stop ∈ disk
  end_path : path stop = 1
  diff : ∀ z ∈ closedBall 0 1, DifferentiableAt ℂ path z
  nodes : ∀ j, (path (a j)).re = 0
  width : ∀ z ∈ closedBall 0 1, |(path z).im| < δ

theorem narrow {δ : ℝ} (hd : 0 < δ) : Nonempty (Narrow δ) := by
  let h := δ/(π+1)
  have hh : 0 < h := by unfold h; positivity
  let u : ℂ := Real.exp h⁻¹
  have hu : u ∈ right := right_real.mpr (Real.exp_pos _)
  obtain ⟨c,hc,hc'⟩ := exists_between (mem_ball_zero_iff.mp (coord_mem hu))
  have cp := (norm_nonneg _).trans_lt hc
  let v := I * (c:ℂ)
  have hv : ‖v‖ = c := by simp [v,abs_of_pos cp]
  have hn : v ≠ 0 := norm_pos_iff.mp (hv.symm ▸ cp : 0 < ‖v‖)
  have hm (z : ℂ) (hz : z ∈ closedBall 0 1) : v*z ∈ disk := by
    rw [disk,mem_ball_zero_iff,norm_mul,hv]
    exact (mul_le_of_le_one_right cp.le (mem_closedBall_zero_iff.mp hz)).trans_lt hc'
  let p (z : ℂ) := (h:ℂ)*Complex.log (clock (v*z))
  refine ⟨⟨p,coord u/v,?_,?_,?_,?_,?_⟩⟩
  · rw [disk,mem_ball_zero_iff,norm_div,hv]
    exact (div_lt_one cp).mpr hc
  · unfold p u
    rw [mul_div_cancel₀ _ hn,clock_coord hu,← Complex.ofReal_log (Real.exp_pos _).le,
      Real.log_exp,← Complex.ofReal_mul,mul_inv_cancel₀ hh.ne',Complex.ofReal_one]
  · intro z hz
    have hd := clock_diff.differentiableAt (isOpen_ball.mem_nhds (hm z hz))
    have hl := Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inl (clock_mem (hm z hz))))
    exact ((hl.comp _ hd).comp z (differentiableAt_id.const_mul v)).const_mul _
  · intro j
    have he : (v * a j).re = 0 := by simp [v,Newton.a]
    simp [p,imaginary_clock (hm _ (ball_subset_closedBall (a_mem j))) he]
  · intro z _
    simp only [p,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      abs_mul,abs_of_pos hh,Complex.log_im]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) hh.le).trans_lt ?_
    unfold h
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith

end DiskGram

end TensorOS
