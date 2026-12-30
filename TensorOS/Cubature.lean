module

public import TensorOS.Cells

@[expose] public section

/-!
# Convergence of the same finite quadratures for every moderate flat pairing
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
open MeasureTheory Metric Separated
namespace Cubature
variable {n : ℕ} {F : Events n → ℂ}

lemma nearby {x y : Events n} (h : dist x y ≤ 1) (k : ℕ) :
    (1+‖y‖)^(-(k:ℝ)) ≤ (1+‖x‖)^(-(k:ℝ)) * 2^k := by
  rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),Real.rpow_natCast,
    Real.rpow_natCast,← div_eq_inv_mul]
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hh := dist_triangle x y 0
  rw [dist_zero_right,dist_zero_right] at hh
  linarith [norm_nonneg y]

lemma pointwise (h : Moderate F) (f : ZeroTest n) (x : Events n) :
    Tendsto (fun k => sample k (fun y => F y * f.val y) x) atTop (𝓝 (F x * f.val x)) := by
  by_cases hx : x ∈ clear n
  · have hc := (h.continuous.continuousAt ((clear_open n).mem_nhds hx)).mul
      (f.val.continuous.continuousAt (x := x))
    apply (hc.tendsto.comp (mesh_limit x)).congr'
    filter_upwards [(mesh_limit x).eventually (closedBall_mem_nhds _ zero_lt_one)] with k hk
    have hu : x ∈ cell k (mesh n k x) :=
      ⟨⟨hx,rfl⟩,mem_closedBall.mpr ((dist_comm _ _).le.trans (mem_closedBall.mp hk))⟩
    rw [sample_eq,indicator_of_mem hu]
    rfl
  · rw [flat_value f (not_not.mp (mt off_diagonals.mp hx)),mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards with k
    rw [sample_eq,indicator_of_notMem (fun h => hx h.1.1)]

theorem convergence (h : Moderate F) (f : ZeroTest n) :
    Tendsto (fun j => sum j (fun y => F y * f.val y)) atTop
      (𝓝 (∫ x, F x * f.val x)) := by
  obtain ⟨k,hk⟩ := integrable_weight n
  obtain ⟨C,N,hc,he⟩ := h.bound
  let D := C * cost N k f.val
  let b := fun x : Events n => (1+‖x‖)^(-(k:ℝ)) * 2^k * D
  have hb : Integrable b := (hk.mul_const _).mul_const _
  let G := fun y => F y * f.val y
  have hu (j : ℕ) : ∀ᵐ x, ‖sample j G x‖ ≤ b x := by
    apply ae_of_all
    intro x
    have hd : 0 ≤ D := mul_nonneg hc (cost_pos _ _ _)
    rw [sample_eq]
    by_cases hx : x ∈ cell j (mesh n j x)
    · rw [indicator_of_mem hx]
      exact (he.majorant hc k f _).trans
        (mul_le_mul_of_nonneg_right (nearby (mem_closedBall.mp hx.2) k) hd)
    · rw [indicator_of_notMem hx,norm_zero]
      unfold b
      positivity
  have ht := tendsto_integral_of_dominated_convergence b
    (fun j => (integrable j G).aestronglyMeasurable) hb hu (ae_of_all _ (pointwise h f))
  exact ht.congr (fun _ => integral_eq _ _)

end Cubature

end TensorOS
