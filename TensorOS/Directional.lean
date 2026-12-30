module

public import TensorWightman.NormalFamily

@[expose] public section

/-!
# Holomorphic directional derivatives by bounded difference quotients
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

def line (x v : X) (t : ℂ) := x + t • v

lemma line_deriv (x v : X) (t : ℂ) : HasDerivAt (line x v) v t := by
  unfold line
  simpa using (((hasDerivAt_id t).smul_const v).const_add x)

lemma dist_line (x v : X) (t : ℂ) : dist (line x v t) x = ‖t‖ * ‖v‖ := by
  rw [line,dist_eq_norm,add_sub_cancel_left,norm_smul]

lemma line_calc (h : DifferentiableAt ℂ f x) (v : X) :
    Tendsto (fun t : ℂ => t⁻¹ * (f (line x v t) - f x))
      (𝓝[≠] 0) (𝓝 (fderiv ℂ f x v)) := by
  have hf : HasFDerivAt f (fderiv ℂ f x) (line x v 0) := by simpa [line] using h.hasFDerivAt
  simpa [Function.comp_def,line] using (hf.comp_hasDerivAt 0 (line_deriv x v 0)).tendsto_slope_zero

def quotient (f : X → ℂ) (v : X) (R : ℝ) (t : ℂ) (y : X) :=
  if ‖t‖ * ‖v‖ < R/2/2 then t⁻¹ * (f (line y v t) - f y) else 0

omit [NormedSpace ℂ X] in
lemma local_sub (hr : 0 < R) : ball x (R/2) ⊆ closedBall x R :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))

lemma quotient_diff (h : DifferentiableOn ℂ f U) (hr : 0 < R)
    (hs : closedBall x R ⊆ U) (v : X) (t : ℂ) :
    DifferentiableOn ℂ (quotient f v R t) (ball x (R/2)) := by
  unfold quotient
  by_cases ht : ‖t‖*‖v‖ < R/2/2
  · have hm : MapsTo (fun y => line y v t) (ball x (R/2)) U := by
      intro y hy
      exact hs (smaller_ball hy (mem_closedBall.mpr (by rw [dist_line]; linarith)))
    simp only [ite_eq_left ht]
    exact ((h.comp (by unfold line; fun_prop) hm).sub
      (h.mono ((local_sub hr).trans hs))).const_mul _
  simp only [ite_eq_right ht]
  exact differentiableOn_const _

lemma quotient_bound (ho : IsOpen U) (h : DifferentiableOn ℂ f U) (hr : 0 < R)
    (hs : closedBall x R ⊆ U) (hb : ∀ y ∈ closedBall x R, ‖f y‖ ≤ C)
    (v : X) (t : ℂ) {y : X} (hy : y ∈ ball x (R/2)) :
    ‖quotient f v R t y‖ ≤ C / (R/2/2) * ‖v‖ := by
  have hc := (norm_nonneg (f x)).trans (hb x (mem_closedBall_self hr.le))
  unfold quotient
  split_ifs with ht
  · by_cases ht' : t = 0
    · rw [ht',inv_zero,zero_mul,norm_zero]; positivity
    have hm : line y v t ∈ ball y (R/2/2) := by rwa [mem_ball,dist_line]
    have he := distance_bound ho h (half_pos hr) ((smaller_ball hy).trans hs)
      (fun z hz => hb z (smaller_ball hy hz)) hm
    rw [dist_line,dist_eq_norm,mul_left_comm] at he
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ht')]
    exact he
  rw [norm_zero]; positivity

theorem directional [ProperSpace X] (ho : IsOpen U) (h : DifferentiableOn ℂ f U) (v : X) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) U := by
  intro x hx
  obtain ⟨R,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨C,hb⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn (h.continuousOn.mono hs)
  have hu : Bounds (quotient f v R) (𝓝[≠] 0) (ball x (R/2)) := by
    intro y hy
    obtain ⟨r,hr',hs'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hy)
    exact ⟨r,hr',hs',_,Eventually.of_forall fun t z hz => quotient_bound ho h hr hs hb v t (hs' hz)⟩
  have hl : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖t‖*‖v‖ < R/2/2 := by
    have ht : ContinuousAt (fun t : ℂ => ‖t‖*‖v‖) 0 := by fun_prop
    exact ht.continuousWithinAt.eventually (gt_mem_nhds (by simpa using half_pos (half_pos hr)))
  have hd := quotient_diff h hr hs v
  have ht := hu.locally_uniform (g := fun y => fderiv ℂ f y v) isOpen_ball hd
    (fun y hy => (line_calc (h.differentiableAt (ho.mem_nhds (hs (local_sub hr hy)))) v).congr'
      (hl.mono fun _ ht => (ite_eq_left ht).symm))
  exact ((derivative_limit isOpen_ball hd ht).1.differentiableAt
    (ball_mem_nhds _ (half_pos hr))).differentiableWithinAt

end SCV

end TensorOS
