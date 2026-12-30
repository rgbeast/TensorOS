module

public import TensorOS.GlueBounds

@[expose] public section

/-!
# Explicit one-dimensional probes with quantitative derivative bounds

The probe is normalized at the center. An integral normalization can
be applied separately. No arbitrary choice of a smooth bump is needed.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → ℂ} {B L C R : ℝ} {N : ℕ}

lemma Cap.enlarge (h : Cap f B L N) (hb : B ≤ C) (hc : 0 ≤ C) (hl : 0 ≤ L) (hr : L ≤ R) :
    Cap f C R N := fun j hj x =>
  (h _ hj x).trans (mul_le_mul hb (pow_le_pow_left₀ hl hr _) (by positivity) hc)

lemma Cap.smul (h : Cap f B L N) (hf : ContDiff ℝ ∞ f) (c : ℂ) :
    Cap (fun x => c*f x) (‖c‖*B) L N := by
  intro j hj x
  change ‖iteratedFDeriv ℝ j (c • f) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((hf.of_le (by exact_mod_cast le_top : ↑j ≤ ∞)).contDiffAt),
    norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ hj x) (norm_nonneg _)

namespace Probe
open Glue

def axis (x : ℝ) : ℂ := (Real.exp 2 : ℂ) * (complex (1-x) * complex (1+x))

lemma axis_smooth : ContDiff ℝ ∞ axis :=
  contDiff_const.mul ((complex_smooth.comp (contDiff_const.sub contDiff_id)).mul
    (complex_smooth.comp (contDiff_const.add contDiff_id)))

@[simp] lemma axis_zero : axis 0 = 1 := by
  simp only [axis,sub_zero,add_zero,complex,expNegInvGlue,not_le.mpr one_pos,
    ite_false,inv_one,← Complex.ofReal_mul,← Real.exp_add]
  norm_num

lemma axis_nonneg (x : ℝ) : ∃ r : ℝ, 0 ≤ r ∧ axis x = r := by
  refine ⟨Real.exp 2 * (expNegInvGlue (1-x) * expNegInvGlue (1+x)),
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (expNegInvGlue.nonneg _)
      (expNegInvGlue.nonneg _)),?_⟩
  simp [axis,complex]

lemma axis_support {x : ℝ} (h : axis x ≠ 0) : |x| < 1 := by
  have hx : expNegInvGlue (1-x) ≠ 0 := fun he => h (by simp [axis,complex,he])
  have hy : expNegInvGlue (1+x) ≠ 0 := fun he => h (by simp [axis,complex,he])
  rw [Ne,expNegInvGlue.zero_iff_nonpos] at hx hy
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma axis_cap (N : ℕ) : Cap axis (Real.exp 2) (16*((N:ℝ)+1)^3) N := by
  let g := fun x : ℝ => complex (x - (-1))
  let A := (2*(N:ℝ)+1)^3
  have hg : ContDiff ℝ ∞ g := complex_smooth.comp (contDiff_id.sub contDiff_const)
  have h : Cap g 1 A N := (cap N).sub (-1)
  have ht : Cap (fun x => complex (1-x)) 1 A N := by
    have he := h.contract hg (-(ContinuousLinearMap.id ℝ ℝ)) (fun _ => by simp)
    simpa [comp_def,g,sub_eq_add_neg,add_comm] using! he
  have hu : Cap (fun x => complex (1+x)) 1 A N := by
    simpa [g,add_comm] using! h
  have hd := ht.mul (complex_smooth.comp (contDiff_const.sub contDiff_id))
    (complex_smooth.comp (contDiff_const.add contDiff_id)) hu
  have he := hd.smul ((complex_smooth.comp (contDiff_const.sub contDiff_id)).mul
    (complex_smooth.comp (contDiff_const.add contDiff_id))) (Real.exp 2 : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_one,mul_one] at he
  refine he.enlarge le_rfl (Real.exp_pos _).le (by unfold A; positivity) ?_
  have hs := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*N+1)
    (by linarith : (2:ℝ)*N+1 ≤ 2*(N+1)) 3
  unfold A
  linarith

end Probe

end TensorOS
