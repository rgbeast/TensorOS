module

public import TensorOS.HardyCircle

@[expose] public section

/-!
# Cauchy representation for the rational divided differences
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Hardy
open Finset Metric
variable {m n k j : ℕ} {x y R : ℝ} {z : ℂ}
open Complex (I)
variable {G : ℂ → ℂ} {B : ℝ}

def kernel (G : ℂ → ℂ) (m k : ℕ) (z : ℂ) := G z / (product m z * (z-a k))

lemma not_node (hr : 7/8 < R) (hz : z ∈ sphere (0:ℂ) R) (k : ℕ) : z-a k ≠ 0 := by
  rw [mem_sphere_zero_iff_norm] at hz
  exact sub_ne_zero.mpr fun he => by rw [he] at hz; linarith [norm_a k]

lemma prod_on_circle (hr : 7/8 < R) (hu : R < 1) (hz : z ∈ sphere (0:ℂ) R) (m : ℕ) :
    product m z ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ => div_ne_zero (not_node hr hz j) ?_
  exact den_ne (node_mem j) ((mem_sphere_zero_iff_norm.mp hz).trans_lt hu).le

lemma kernel_integrable (hr : 7/8 < R) (hu : R < 1)
    (hG : DifferentiableOn ℂ G (closedBall 0 R)) (m k : ℕ) :
    CircleIntegrable (kernel G m k) 0 R := by
  apply ContinuousOn.circleIntegrable (by linarith)
  have hc : ContinuousOn (product m) (sphere (0:ℂ) R) :=
    fun _ hz => (product_diff m ((mem_sphere_zero_iff_norm.mp hz).trans_lt hu).le).continuousAt.continuousWithinAt
  exact (hG.continuousOn.mono sphere_subset_closedBall).div
    (hc.mul (continuousOn_id.sub continuousOn_const)) fun _ hz =>
      mul_ne_zero (prod_on_circle hr hu hz _) (not_node hr hz _)

lemma contour_aux (hr : 7/8 < R) (hu : R < 1)
    (hG : DifferentiableOn ℂ G (closedBall 0 R)) (h : m ≤ k) :
    (∮ z in C(0,R), kernel G m k z) = (2 * π * I : ℂ) * divided (G ∘ a) m k := by
  induction m generalizing k with
  | zero =>
    have he : a k ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by linarith [norm_a k])
    simpa only [kernel,product,Finset.range_zero,Finset.prod_empty,one_mul,divided_zero,comp_apply,
      smul_eq_mul,div_eq_inv_mul] using hG.circleIntegral_sub_inv_smul he
  | succ m ih =>
    have he : EqOn (kernel G (m+1) k)
        (fun z => (a k - a m)⁻¹ *
          ((1-a m*a k) * kernel G m k z - (1-a m*a m) * kernel G m m z)) (sphere 0 R) := by
      intro z hz
      have hm := not_node hr hz m
      have hk := not_node hr hz k
      have hb := prod_on_circle hr hu hz m
      have hp := sub_ne_zero.mpr (a_ne h)
      have hd := den_pos m ((mem_sphere_zero_iff_norm.mp hz).trans_lt hu).le
      have hf : factor (node m) z = (z-a m)/(1-a m*z) := rfl
      simp only [kernel,product_succ,hf]
      field_simp
      ring
    have hi := kernel_integrable hr hu hG m
    have hci (c : ℂ) (j : ℕ) : CircleIntegrable (fun z => c * kernel G m j z) 0 R :=
      (hi j).const_mul c
    rw [circleIntegral.integral_congr (by linarith) he,circleIntegral.integral_const_mul,
      circleIntegral.integral_sub (hci _ k) (hci _ m),
      circleIntegral.integral_const_mul,circleIntegral.integral_const_mul,
      ih (Nat.le_of_succ_le h),ih le_rfl,divided_succ]
    ring

theorem analytic_bound (hG : DifferentiableOn ℂ G (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, ‖G z‖ ≤ B) (m : ℕ) : ‖coeff m (G ∘ a)‖ ≤ 2*B := by
  obtain ⟨h₁,h₂⟩ := radius_mem m
  have hB := (norm_nonneg _).trans (hb (a m) (mem_ball_zero_iff.mpr (by linarith [norm_a m])))
  have hb' (z : ℂ) (hz : z ∈ sphere (0:ℂ) (radius m)) : ‖kernel G m m z‖ ≤ 2*B := by
    rw [kernel,norm_div,div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (circle_bound m hz))]
    have hg := hb z (closedBall_subset_ball h₂ (sphere_subset_closedBall hz))
    nlinarith [mul_le_mul_of_nonneg_left (circle_bound m hz) hB]
  have hc := circleIntegral.norm_integral_le_of_norm_le_const (by linarith) hb'
  rw [contour_aux h₁ h₂ (hG.mono (closedBall_subset_ball h₂)) le_rfl,norm_mul,
    norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le] at hc
  norm_num at hc
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  refine hc.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h₂.le) (by positivity)

end Hardy

end TensorOS
