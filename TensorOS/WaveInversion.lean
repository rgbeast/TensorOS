module

public import TensorOS.WaveL1

@[expose] public section

/-!
# Local Fourier inversion in the topology of the Schwartz space

A continuous functional can be interchanged with a modulated Schwartz
integral by TensorWightman's SchwartzIntegral.interchange.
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


def modes (χ : Test n) (v : Frequencies n) : Test n :=
  Modulation.shift (K := waves (flat n)) (waves_re _) χ v

lemma modes_apply (χ : Test n) (v : Frequencies n) (x : Events n) :
    modes χ v x = Complex.exp (waves (flat n) v x) * χ x := rfl

def reading (W : Form n) (χ : Test n) : Frequencies n → ℂ := fun v => W (modes χ v)

lemma reading_continuous (W : Form n) (χ : Test n) : Continuous (reading W χ) :=
  W.continuous.comp (Modulation.shift_continuous (K := waves (flat n)) (waves_re _) χ)

def kernel (y : Events n) (v : Frequencies n) := Complex.exp (-(waves (flat n) v y))

lemma kernel_norm (y : Events n) (v : Frequencies n) : ‖kernel y v‖ = 1 := by
  rw [kernel,Complex.norm_exp,Complex.neg_re,waves_re,neg_zero,Real.exp_zero]

lemma kernel_continuous (n : ℕ) : Continuous (Function.uncurry (@kernel n)) := by
  change Continuous (fun p : Events n × Frequencies n => Complex.exp (-(waves (flat n) p.2 p.1)))
  fun_prop

def spectrum (f : Test n) : SchwartzMap (Frequencies n) ℂ :=
  𝓕 (JointVacuum.changeVariables (flat n).symm f)

lemma expand (f : Test n) (x : Events n) :
    f x = ∫ v, Complex.exp (waves (flat n) v x) * spectrum f v := by
  let g := JointVacuum.changeVariables (flat n).symm f
  have he : 𝓕⁻ (spectrum f) = g := FourierPair.fourierInv_fourier_eq g
  have hs := congrArg (fun h : SchwartzMap (Frequencies n) ℂ => h (flat n x)) he
  change 𝓕⁻ (spectrum f) (flat n x) = f ((flat n).symm (flat n x)) at hs
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',ContinuousLinearEquiv.symm_apply_apply] at hs
  exact hs.symm

lemma spectrum_apply (f : Test n) (v : Frequencies n) :
    spectrum f v = ∫ y, kernel y v * f y := by
  rw [spectrum,SchwartzMap.fourier_coe,Real.fourier_eq',
    ← (flat_volume n).integral_comp (flat n).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with y
  change Complex.exp _ * f ((flat n).symm (flat n y)) = kernel y v * f y
  rw [ContinuousLinearEquiv.symm_apply_apply,kernel,waves_apply,real_inner_comm (flat n y),
    neg_mul,neg_mul,Complex.ofReal_neg,neg_mul]

theorem test_inversion (W : Form n) (χ f g : Test n) (he : ∀ x, g x = f x * χ x) :
    W g = ∫ v, spectrum f v * reading W χ v := by
  have h : SchwartzIntegral.SummableTests volume (fun v => spectrum f v • modes χ v) :=
    Modulation.summable (K := waves (flat n)) (waves_re _) (spectrum f) χ volume
  have hg : g = h.test := by
    apply SchwartzMap.ext
    intro x
    change g x = ∫ v, (spectrum f v • modes χ v) x
    rw [he,expand f x,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with v
    rw [_root_.smul_apply,smul_eq_mul,modes_apply]
    ring
  rw [hg,SchwartzIntegral.interchange]
  exact integral_congr_ae (ae_of_all _ fun v => map_smul W _ _)

end Local

end TensorOS
