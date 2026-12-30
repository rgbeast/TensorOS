module

public import TensorOS.TaylorControl

@[expose] public section

/-!
# Complex Fréchet differentiability implies analyticity in finite dimension

Adapted from TensorWightman v1.0.0, Boosts.lean (Apache-2.0).
The argument now uses iterated directional derivatives of any holomorphic
function in a proper complex normed space.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace SCV
open Metric NormalFamily
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {U : Set X} {f : X → ℂ} {x v : X} {R C : ℝ} {n : ℕ}
variable [ProperSpace X]

theorem Control.expansion (b : Control U f x) :
    HasFPowerSeriesOnBall f b.series x b.r := by
  refine ⟨b.radius,by exact_mod_cast b.r_pos,?_⟩
  intro v hv
  rw [Metric.eball_coe,mem_ball,dist_zero_right] at hv
  let r : ℝ≥0 := 2
  have hr : 0 < r := by norm_num [r]
  have hi : MapsTo (line x v) (closedBall (0:ℂ) r) U := by
    intro z hz
    apply b.sub
    rw [mem_closedBall,dist_line]
    have hz' : ‖z‖ ≤ 2 := by simpa [r] using! mem_closedBall_zero_iff.mp hz
    exact (mul_le_mul hz' hv.le (norm_nonneg _) (by norm_num)).trans b.r_small
  have h₀ := hi (mem_closedBall_self r.2)
  have h₁ : (1:ℂ) ∈ Metric.eball 0 (r:ENNReal) := by
    rw [Metric.eball_coe,mem_ball,dist_zero_right,norm_one]
    norm_num [r]
  have hd := (b.diff.comp (fun z _ => (line_deriv x v z).differentiableAt.differentiableWithinAt)
    hi).hasFPowerSeriesOnBall hr
  have hh := hd.hasSum_iteratedFDeriv h₁
  rw [zero_add,Function.comp_apply,show line x v 1 = x + v by rw [line,_root_.one_smul ℂ v]] at hh
  convert hh using 1
  funext n
  rw [b.series_apply,← iteratedDeriv_eq_iteratedFDeriv,diagonal b.openSet b.diff _ _ h₀,
    line,_root_.zero_smul ℂ v,add_zero]

theorem analytic (ho : IsOpen U) (h : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro x hx
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨C,hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn (h.continuousOn.mono hs)
  have hp := (norm_nonneg (f x)).trans (hC _ (mem_closedBall_self hR.le))
  let b : Control U f x := ⟨C+1,R,by linarith,hR,ho,h,hs,fun y hy => (hC y hy).trans (le_add_of_nonneg_right zero_le_one)⟩
  exact b.expansion.analyticAt

end SCV

end TensorOS
