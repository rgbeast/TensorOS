module

public import TensorOS.WaveInversion

@[expose] public section

/-!
# A continuous density after multiplication by a local probe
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
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace
open Residual (waves waves_apply waves_re)
namespace Local
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}


variable {W : Form n} {χ : Test n} {F : Frequencies n → ℂ}

def inverse (F : Frequencies n → ℂ) (y : Events n) := ∫ v, kernel y v * F v

lemma inverse_continuous (h : Integrable F) : Continuous (inverse F) := by
  refine continuous_of_dominated (F := fun y v => kernel y v * F v) (fun y => ?_)
    (fun y => ?_) h.norm ?_
  · have he : Continuous (kernel y) :=
      (kernel_continuous n).comp (f := fun v => (y,v)) (continuous_const.prodMk continuous_id)
    exact he.aestronglyMeasurable.mul h.aestronglyMeasurable
  · filter_upwards with v
    simp [kernel_norm]
  · filter_upwards with v
    have he : Continuous (fun y => kernel y v) :=
      (kernel_continuous n).comp (f := fun y => (y,v)) (continuous_id.prodMk continuous_const)
    exact he.mul continuous_const

lemma inverse_bound (hb : ∀ v, ‖F v‖ ≤ B^n * major v) (y : Events n) :
    ‖inverse F y‖ ≤ (B * π^4)^n := by
  have hi := (major_integrable n).const_mul (B^n)
  apply (norm_integral_le_of_norm_le hi ?_).trans_eq
  · rw [integral_const_mul,major_integral,mul_pow B]
  filter_upwards with v
  simpa only [norm_mul,kernel_norm,one_mul] using hb v

lemma inverse_pair (hc : Continuous F) (h : Integrable F) (f : Test n) :
    (∫ v, spectrum f v * F v) = ∫ y, inverse F y * f y := by
  have hf : Integrable f := by
    let g := JointVacuum.changeVariables (flat n).symm f
    have he : ⇑f = g ∘ (flat n) := by
      funext x
      change f x = f ((flat n).symm (flat n x))
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [he]
    exact (flat_volume n).integrable_comp_of_integrable (g.integrable (μ := volume))
  have hi : Integrable (Function.uncurry fun y v => kernel y v * F v * f y)
      (volume.prod volume) := by
    apply (hf.norm.mul_prod h.norm).mono'
    · exact (((kernel_continuous n).mul (hc.comp continuous_snd)).mul
        (f.continuous.comp continuous_fst)).aestronglyMeasurable
    filter_upwards with z
    simp only [Function.uncurry,norm_mul,kernel_norm,one_mul]
    exact le_of_eq (mul_comm _ _)
  simp only [inverse,← integral_mul_const]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with v
  rw [spectrum_apply,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_right_comm _ _ _)

theorem continuous_density (W : Form n) (χ : Test n)
    (hb : ∀ v, ‖reading W χ v‖ * (1+‖waves (flat n) v‖)^(8*n) ≤ B^n) :
    ∃ A : Events n → ℂ, Continuous A ∧ (∀ y, ‖A y‖ ≤ (B * π^4)^n) ∧
      ∀ f g : Test n, (∀ x, g x = f x * χ x) → W g = ∫ y, A y * f y := by
  have hc := reading_continuous W χ
  have hm v := weighted_le (hb v)
  have hi : Integrable (reading W χ) :=
    ((major_integrable n).const_mul (B^n)).mono' hc.aestronglyMeasurable (ae_of_all _ hm)
  exact ⟨_,inverse_continuous hi,inverse_bound hm,
    fun f g he => (test_inversion W χ f g he).trans (inverse_pair hc hi f)⟩

end Local

end TensorOS
