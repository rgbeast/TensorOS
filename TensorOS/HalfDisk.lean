module

public import TensorOS.NewtonTrace

@[expose] public section

/-!
# A two-constants estimate on the closed upper half-disk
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

def cap := closedBall (0:ℂ) 1 ∩ {w : ℂ | 0 ≤ w.im}

lemma cap_closed : IsClosed cap := isClosed_closedBall.inter
  (isClosed_le continuous_const Complex.continuous_im)

lemma arc (hz : z ∈ frontier cap) : z ∈ cap ∧ (z.im = 0 ∨ ‖z‖ = 1) := by
  have hu : z ∈ cap := cap_closed.closure_eq ▸ hz.1
  refine ⟨hu,or_iff_not_imp_left.mpr fun h => ?_⟩
  by_contra hh
  have hl : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hu.1) hh
  have hi : 0 < z.im := lt_of_le_of_ne hu.2 (Ne.symm h)
  apply hz.2
  exact mem_interior_iff_mem_nhds.mpr (inter_mem
    (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hl))
    (Complex.continuous_im.continuousAt.eventually ((lt_mem_nhds hi).mono fun _ h => h.le)))

def barrier (z : ℂ) := z^2 - 2*I*z

lemma barrier_re (z : ℂ) : (barrier z).re = ‖z‖^2 + 2*z.im*(1-z.im) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [barrier,pow_two]
  ring

lemma boundary (hz : z ∈ frontier cap) : 0 ≤ (barrier z).re ∧ (z.im = 0 ∨ 1 ≤ (barrier z).re) := by
  obtain ⟨hz,h⟩ := arc hz
  have h₀ : 0 ≤ z.im := hz.2
  have h₁ : z.im ≤ 1 := (le_abs_self _).trans
    ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp hz.1))
  have he : 0 ≤ 2*z.im*(1-z.im) := by have := sub_nonneg.mpr h₁; positivity
  rw [barrier_re]
  exact ⟨add_nonneg (sq_nonneg _) he,h.imp_right fun h => by rw [h]; linarith⟩

/-- The exponential loss on the arc is attenuated by twice the height. -/
theorem two_constants {g : ℂ → ℂ} (h : DifferentiableOn ℂ g (closedBall 0 1))
    (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hd : ∀ z ∈ closedBall (0:ℂ) 1, z.im = 0 → ‖g z‖ ≤ B)
    (hc : ∀ z ∈ closedBall (0:ℂ) 1, ‖g z‖ ≤ B * Real.exp L)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : ‖g (I*t)‖ ≤ B * Real.exp (2*t*L) := by
  let F (z : ℂ) := g z * Complex.exp (-(L:ℂ)*barrier z)
  have hf : DifferentiableOn ℂ F cap :=
    (h.mono inter_subset_left).mul (by unfold barrier; fun_prop)
  have hn (z : ℂ) : ‖F z‖ ≤ B ↔ ‖g z‖ ≤ B * Real.exp (L*(barrier z).re) := by
    simp only [F,norm_mul,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Real.exp_neg]
    rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he (z : ℂ) (hz : z ∈ frontier cap) : ‖F z‖ ≤ B := by
    have hm := (arc hz).1.1
    rw [hn]
    obtain ⟨h₀,h₁⟩ := boundary hz
    rcases h₁ with ha|ha
    · exact (hd _ hm ha).trans (le_mul_of_one_le_right hb (Real.one_le_exp (mul_nonneg hl h₀)))
    exact (hc _ hm).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (le_mul_of_one_le_right hl ha)) hb)
  have hm : I*t ∈ cap := by
    simp [cap,Complex.norm_real,abs_of_nonneg ht,ht,hu]
  have hF := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset (show cap ⊆ closedBall (0:ℂ) 1 from inter_subset_left))
    (show DiffContOnCl ℂ F cap from DifferentiableOn.diffContOnCl (cap_closed.closure_eq.symm ▸ hf))
    he (subset_closure hm)
  apply ((hn _).mp hF).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb
  rw [mul_comm L]
  apply mul_le_mul_of_nonneg_right _ hl
  simp [barrier,pow_two]
  nlinarith

end Cross

end TensorOS
