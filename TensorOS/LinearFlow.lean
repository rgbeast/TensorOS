module

public import TensorOS.SpectralReduction
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Differentiating linear changes of a Schwartz test

The scalar fundamental theorem of calculus and the test integral
from TensorWightman suffice to differentiate after evaluating at an
arbitrary tempered distribution. This extends the argument of
SchwartzRate to linear flows.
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
open MeasureTheory SchwartzIntegral JointVacuum
open scoped Interval
namespace Flow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → SchwartzMap E ℂ}

def rate (D : E →L[ℝ] E) : SchwartzMap E ℂ →L[ℝ] SchwartzMap E ℂ :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.id ℝ (E →L[ℝ] ℂ))
    D.hasTemperateGrowth).comp (SchwartzMap.fderivCLM ℝ E ℂ)

lemma rate_apply (D : E →L[ℝ] E) (f : SchwartzMap E ℂ) (x : E) :
    rate D f x = fderiv ℝ f x (D x) := by
  simp only [rate,ContinuousLinearMap.comp_apply,SchwartzMap.bilinLeftCLM_apply,
    SchwartzMap.fderivCLM_apply,ContinuousLinearMap.id_apply]

lemma rate_support (D : E →L[ℝ] E) (f : SchwartzMap E ℂ) :
    tsupport ⇑(rate D f) ⊆ tsupport ⇑f := by
  apply Subset.trans _ (SchwartzMap.tsupport_fderivCLM_subset ℝ f)
  apply closure_mono
  intro x hx
  contrapose! hx
  rw [notMem_support] at *
  rw [rate_apply,← SchwartzMap.fderivCLM_apply ℝ,hx]
  rfl

lemma integral_le (T : SchwartzMap E ℂ →L[ℂ] ℂ) (D : E →L[ℝ] E)
    (hc : Continuous F) (hd : ∀ t x, HasDerivAt (fun s => F s x) (rate D (F t) x) t)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, T (rate D (F t))) = T (F b) - T (F a) := by
  have hv := (rate D).continuous.comp hc
  have h : SummableTests (volume.restrict (Ioc a b))
      (fun t => rate D (F t)) :=
    ⟨hv,fun k j => (((sn_cont k j).comp hv).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self⟩
  have he : h.test = F b - F a := by
    apply SchwartzMap.ext
    intro x
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := b) (f := fun t => F t x)
      (f' := fun t => rate D (F t) x) (fun t _ => hd t x)
      (((TensorWightman.pointEvaluation x).continuous.comp hv).intervalIntegrable a b)
    rw [intervalIntegral.integral_of_le hab] at hi
    exact hi
  rw [intervalIntegral.integral_of_le hab,← interchange h T,he,map_sub]

theorem derivative (T : SchwartzMap E ℂ →L[ℂ] ℂ) (D : E →L[ℝ] E)
    (hc : Continuous F) (hd : ∀ t x, HasDerivAt (fun s => F s x) (rate D (F t) x) t)
    (t : ℝ) : HasDerivAt (fun s => T (F s)) (T (rate D (F t))) t := by
  let g (s) := T (rate D (F s))
  have hg : Continuous g := T.continuous.comp ((rate D).continuous.comp hc)
  have he (s : ℝ) : T (F s) = (∫ u in (0:ℝ)..s, g u) + T (F 0) := by
    apply eq_add_of_sub_eq
    rcases le_total 0 s with h|h
    · exact (integral_le T D hc hd h).symm
    rw [intervalIntegral.integral_symm]
    exact ((congrArg Neg.neg (integral_le T D hc hd h)).trans (neg_sub _ _)).symm
  rw [funext he]
  exact (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const _

theorem pull [FiniteDimensional ℝ E] (T : SchwartzMap E ℂ →L[ℂ] ℂ)
    (D : E →L[ℝ] E) (e : ℝ → E ≃L[ℝ] E)
    (he : ∀ x, Continuous (fun s => (e s).symm x))
    (hd : ∀ t x, HasDerivAt (fun s => e s x) (e t (D x)) t)
    (f : SchwartzMap E ℂ) (t : ℝ) :
    HasDerivAt (fun s => T (changeVariables (e s) f))
      (T (rate D (changeVariables (e t) f))) t := by
  apply derivative
  · have h : Continuous (fun s => (e s).toContinuousLinearMap) :=
      continuous_clm_apply.mpr fun x => continuous_iff_continuousAt.mpr
        fun s => (hd s x).continuousAt
    exact continuous_pullback e h (continuous_clm_apply.mpr he) f
  intro s x
  have h := ((f.differentiable _).hasFDerivAt.comp x (e s).toContinuousLinearMap.hasFDerivAt)
  rw [rate_apply,show fderiv ℝ (changeVariables (e s) f) x = _ from h.fderiv]
  exact (f.differentiable _).hasFDerivAt.comp_hasDerivAt s (hd s x)

end Flow

end TensorOS
