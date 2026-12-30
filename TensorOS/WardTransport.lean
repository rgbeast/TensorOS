module

public import TensorOS.EuclideanWard

@[expose] public section

/-!
# An affine change of coordinates in the weak rotation equation

The common Haar factor can be left unevaluated. We multiply the
identity in physical coordinates by it before changing variables.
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
open MeasureTheory JointVacuum
open Boost
open Complex (I)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
  {B : ComponentData.Kernels r} {f : Test n} {u : Times n} {d : Axis}
namespace Ward
variable (e : Events n ≃L[ℝ] Events n) (v : Events n)

def placed (e : Events n ≃L[ℝ] Events n) (v : Events n) (f : Test n) :=
  translateTest v (changeVariables e.symm f)

lemma placed_eval (x : Events n) : placed e v f (e x + v) = f x := by
  change f (e.symm (e x + v - v)) = _
  rw [add_sub_cancel_right,e.symm_apply_apply]

lemma placed_derivative (x : Events n) (D : Events n →L[ℝ] Events n) :
    Flow.rate D (placed e v f) (e x + v) =
      fderiv ℝ f x (e.symm (D (e x + v))) := by
  have he := ((e.toContinuousLinearMap.hasFDerivAt (x := x)).add_const v)
  have hd := (((placed e v f).differentiable _).hasFDerivAt.comp x he)
  have hf : (⇑(placed e v f) ∘ fun x => e.toContinuousLinearMap x + v) = f := funext (placed_eval e v)
  rw [hf] at hd
  rw [Flow.rate_apply,hd.fderiv,ContinuousLinearMap.comp_apply]
  simp

lemma jacobian :
    ∃ c : ℂ, ∀ g : Events n → ℂ, (∫ x, g (e x + v)) = c * ∫ x, g x := by
  let L := e.toLinearEquiv.toLinearMap
  let c := ENNReal.ofReal |(LinearMap.det L)⁻¹|
  have he : Measure.map e volume = c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨c.toReal,fun g => ?_⟩
  have h := e.toHomeomorph.measurableEmbedding.integral_map
    (μ := volume) (fun x => g (x + v))
  change (∫ x, g (x+v) ∂Measure.map e volume) = (∫ x, g (e x + v)) at h
  rw [← h,he,integral_smul_measure,integral_add_right_eq_self,Complex.real_smul]

theorem transport (h : E1 S) (ha : OrderedDensity S A) (i : Fin n → Index r) (d : Axis)
    (hc : HasCompactSupport ⇑f) (ho : ∀ x ∈ tsupport ⇑f, e x + v ∈ chronological n) :
    (∫ x, A i (e x + v) * fderiv ℝ f x (e.symm (spin d n (e x + v)))) =
      ∑ j : Indices i, coefficient d i j * ∫ x, A (reindex i j) (e x + v) * f x := by
  let m : Events n ≃ₜ Events n := (Homeomorph.subRight v).trans e.symm.toHomeomorph
  have hp : HasCompactSupport ⇑(placed e v f) := hc.comp_homeomorph m
  have hs : tsupport ⇑(placed e v f) ⊆ chronological n := by
    intro x hx
    have he : e.symm (x-v) ∈ tsupport ⇑f := tsupport_comp_subset_preimage f m.continuous hx
    simpa using! ho _ he
  obtain ⟨c,he⟩ := jacobian e v
  have hb (k : Fin n → Index r) :
      (∫ x, A k (e x + v) * f x) = c * ∫ x, A k x * placed e v f x := by
    simpa only [placed_eval] using! he (fun x => A k x * placed e v f x)
  have hd := he (fun x => A i x * Flow.rate (spin d n) (placed e v f) x)
  simp only [placed_derivative] at hd
  rw [hd,euclidean_integral h ha i d hp hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hb,mul_left_comm]

end Ward

end TensorOS
