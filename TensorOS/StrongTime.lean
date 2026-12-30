module

public import TensorOS.PointHankel
public import TensorOS.Cluster

@[expose] public section

/-!
# The strong large-time limit of a reflected point state

The norm on a time translate decreases. The Hankel identity then controls
the full two-copy inner product, even for different times tending to infinity.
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
open scoped InnerProductSpace
open TensorOS.Oscillation (advance advance_add)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
namespace OrderedDensity
variable (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
include h et e

theorem gap_self (a : Word r) {s : ℝ} (hs : 0 ≤ s) :
    pointGap A a a s = (‖e.state (a.later (s/2) (div_nonneg hs zero_le_two))‖^2 : ℝ) := by
  calc
    _ = pointForm A (a.later (s/2) (div_nonneg hs zero_le_two)) (a.later (s/2) (div_nonneg hs zero_le_two)) :=
      (congrArg (pointGap A a a) (add_halves s).symm).trans
        (pointGap_combine h et _ _ (div_nonneg hs zero_le_two) (div_nonneg hs zero_le_two))
    _ = _ := by rw [← e.point_inner h, inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl

theorem gap_decreases (a : Word r) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (pointGap A a a t).re ≤ (pointGap A a a s).re := by
  rcases hst.eq_or_lt with hst|hst
  · exact le_of_eq (by rw [hst])
  let b := a.later (s/2) (div_nonneg hs zero_le_two)
  have he : pointGap A a a s = pointForm A b b :=
    (congrArg (pointGap A a a) (add_halves s).symm).trans
      (pointGap_combine h et _ _ (div_nonneg hs zero_le_two) (div_nonneg hs zero_le_two))
  have hf : pointGap A a a t = pointGap A b b (t-s) := by
    have hh := pointGap_combine h et a a (div_nonneg hs zero_le_two)
      (add_nonneg (div_nonneg hs zero_le_two) (sub_nonneg.mpr hst.le))
    rw [show s/2 + (s/2+(t-s)) = t by ring] at hh
    rw [hh]
    change parity a.labels * A (joined a.labels a.labels)
      (glue b.config (a.config + advance a.size (s/2+(t-s)))) =
      parity a.labels * A (joined a.labels a.labels)
        (glue b.config (a.config + advance a.size (s/2) + advance a.size (t-s)))
    rw [advance_add,add_assoc]
  rw [he,hf]
  exact (Complex.re_le_norm _).trans (h.contract et e _ (sub_pos.mpr hst))

theorem later_norm (a : Word r) {s : ℝ} (hs : 0 ≤ s) :
    ‖e.state (a.later s hs)‖ ≤ ‖e.state a‖ := by
  have ht := h.gap_decreases et e a le_rfl (add_nonneg hs hs)
  rw [pointGap_combine h et _ _ hs hs,pointGap_zero,← e.point_inner h,← e.point_inner h,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at ht
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,Complex.ofReal_re] at ht
  exact le_of_sq_le_sq ht (norm_nonneg _)

theorem later_limit (a : Word r) {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    (ht : Tendsto s atTop atTop) :
    ∃ v, Tendsto (fun k => e.state (a.later (s k) (hs k))) atTop (𝓝 v) := by
  let f := fun t : ℝ => (pointGap A a a (max t 0)).re
  have ha : Antitone f := fun _ _ hst =>
    h.gap_decreases et e a (le_max_right _ _) (max_le_max hst le_rfl)
  have hb : BddBelow (range f) := by
    refine ⟨0,forall_mem_range.mpr fun t => ?_⟩
    simp only [f,h.gap_self et e a (le_max_right t 0),Complex.ofReal_re]
    positivity
  have hu : Tendsto (fun k : ℕ × ℕ => s k.1 + s k.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_atTop_mono (fun k => le_add_of_nonneg_right (hs k.2)) (ht.comp tendsto_fst)
  refine ⟨_,Reflection.KernelLimit.tends (z := (↑(⨅ t, f t) : ℂ)) ?_⟩
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_atTop_ciInf ha hb).comp hu)).congr'
  filter_upwards with k
  rw [e.point_inner h,← pointGap_combine h et]
  have h0 := add_nonneg (hs k.1) (hs k.2)
  simp only [f,Function.comp_apply,max_eq_left h0,h.gap_self et e a h0,Complex.ofReal_re]

end OrderedDensity

end TensorOS
