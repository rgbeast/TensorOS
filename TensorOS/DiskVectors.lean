module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import TensorOS.GramCoefficients
public import TensorOS.NewtonTrace

@[expose] public section

/-!
# Recovering vectors inside the disk by Hilbert-norm convergence
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace DiskGram
open Metric Newton
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v u : ℕ → H} {K : ℂ → ℂ → ℂ} {z w : ℂ}

def series (v : ℕ → H) (z : ℂ) := ∑' m, basis m z • linear v m

lemma sample (v : ℕ → H) (k : ℕ) : series v (a k) = v k := by
  rw [series,tsum_eq_sum (s := Finset.range (k+1))]
  · apply ext_inner_left ℂ
    intro x
    simp only [inner_sum,inner_smul_right,linear_right]
    exact Hardy.interpolate (fun j => ⟪x,v j⟫_ℂ) k
  intro m hm
  rw [basis_vanish (by simp at hm; omega : k < m),zero_smul]

theorem Bounded.diff [CompleteSpace H] (h : Bounded v) :
    DifferentiableOn ℂ (series v) disk := by
  obtain ⟨C,hC⟩ := h
  intro z hz
  obtain ⟨R,hR,hr⟩ := exists_between (mem_ball_zero_iff.mp hz)
  obtain ⟨ha,hb⟩ := Hardy.decay_mem ((norm_nonneg _).trans hR.le) hr
  let F (m : ℕ) (w : ℂ) := basis m w • linear v m
  have hd (m : ℕ) : DifferentiableOn ℂ (F m) (ball 0 R) := by
    intro w hw
    exact ((basis_diff m ((mem_ball_zero_iff.mp hw).trans hr).le).smul
      (differentiableAt_const _)).differentiableWithinAt
  have hu (m : ℕ) (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : ‖F m w‖ ≤ 2*(decay R)^m*C := by
    unfold F
    rw [norm_smul]
    exact mul_le_mul (Hardy.basis_bound (mem_ball_zero_iff.mp hw).le hr m) (hC m)
      (norm_nonneg _) (by positivity)
  have hs := tendstoUniformlyOn_tsum
    (((summable_geometric_of_lt_one ha.le hb).mul_left 2).mul_right C) hu
  have hq : DifferentiableOn ℂ (series v) (ball 0 R) :=
    (VectorLimits.derivative_limit isOpen_ball
      (fun s => DifferentiableOn.fun_sum fun j _ => hd j) hs.tendstoLocallyUniformlyOn).1
  exact (hq.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hR))).differentiableWithinAt

lemma identity {G H : ℂ → ℂ} (h : DifferentiableOn ℂ G disk)
    (k : DifferentiableOn ℂ H disk) (he : ∀ j, G (a j) = H (a j)) :
    EqOn G H disk := by
  have hm : MapsTo coord right disk := fun _ => coord_mem
  have hr : EqOn (G ∘ coord) (H ∘ coord) right := sample_unique (h.comp coord_diff hm)
    (k.comp coord_diff hm) fun j => by rw [comp_apply,comp_apply,coord_node,he]
  intro z hz
  simpa only [comp_apply,coord_clock hz] using hr (clock_mem hz)

lemma conjugate (hz : z ∈ disk) : conj z ∈ disk := by
  simpa [disk,mem_ball_zero_iff] using hz

variable [CompleteSpace H]
theorem Bounded.right_test (h : Bounded v) (x : H) :
    DifferentiableOn ℂ (fun z => ⟪x,series v z⟫_ℂ) disk :=
  (innerSL ℂ x).differentiable.comp_differentiableOn h.diff

theorem Bounded.left_test (h : Bounded v) (x : H) :
    DifferentiableOn ℂ (fun z => ⟪series v (conj z),x⟫_ℂ) disk := by
  intro z hz
  have ha := (h.right_test x).differentiableAt (isOpen_ball.mem_nhds (conjugate hz))
  have he := ha.conj_conj
  rw [starRingEnd_self_apply] at he
  simpa only [Function.comp_def,inner_conj_symm] using he.differentiableWithinAt (s := disk)

end DiskGram

end TensorOS
