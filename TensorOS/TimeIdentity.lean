module

public import TensorOS.Temporal

@[expose] public section

/-!
# Uniqueness of time continuation on ordered slices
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
namespace Chronos
open Complex (I)
variable {n : ℕ} {z : Fin n → ℂ} {f g : (Fin n → ℂ) → ℂ}

def through (z : Fin n → ℂ) (w : ℂ) :=
  fun j => ((z j).re:ℂ) + (w*I)*(z j).im

lemma through_differentiable (z : Fin n → ℂ) : Differentiable ℂ (through z) :=
  differentiable_pi.mpr fun _ =>
    differentiable_const _ |>.add ((differentiable_id.mul_const I).mul_const _)

lemma through_mem (hz : z ∈ tube n) (s : ℝ) : through z s ∈ tube n := by
  show StrictMono fun j => (through z s j).re
  simpa [through] using (show StrictMono fun j => (z j).re from hz)

lemma through_imag (z : Fin n → ℂ) (s : ℝ) :
    through z (s*I) = Newton.asComplex (fun j => (z j).re - s*(z j).im) := by
  funext j
  simp [through,Newton.asComplex,mul_assoc,sub_eq_add_neg]

lemma through_one (z : Fin n → ℂ) : through z 1 = z := by
  funext j
  simp [through,mul_comm I]

theorem identity (hf : DifferentiableOn ℂ f (tube n)) (hg : DifferentiableOn ℂ g (tube n))
    (he : ∀ t : Fin n → ℝ, StrictMono t → f (Newton.asComplex t) = g (Newton.asComplex t)) :
    EqOn f g (tube n) := by
  intro z hz
  let V := through z ⁻¹' tube n
  have hd := through_differentiable z
  have ho : IsOpen V := (tube_open n).preimage hd.continuous
  have ha : DifferentiableOn ℂ ((f-g) ∘ through z) V :=
    (hf.sub hg).comp hd.differentiableOn fun _ h => h
  have hb : ∀ᶠ s : ℝ in 𝓝 0, ((f-g) ∘ through z) (s*I) = 0 := by
    have ht : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝 0) (𝓝 (↑(0:ℝ):ℂ)) := by
      simpa using! (Complex.continuous_ofReal.mul (continuous_const (y := I))).tendsto 0
    filter_upwards [ht.eventually (ho.eventually_mem (through_mem hz 0))] with s hs
    have hm : through z (s*I) ∈ tube n := hs
    rw [through_imag,real_tube] at hm
    rw [Function.comp_apply,Pi.sub_apply,through_imag,he _ hm,sub_self]
  have h := axis_identity ho ha (through_mem hz) hb 1
  rw [Complex.ofReal_one,Function.comp_apply,Pi.sub_apply,through_one,sub_eq_zero] at h
  exact h

theorem Continues.unique {a : Events n → ℂ} {G H : FunctionAt n}
    (h : Continues a G) (k : Continues a H) (x : Events n) : EqOn (G x) (H x) (tube n) :=
  identity (h.holomorphic x) (k.holomorphic x) fun t ht =>
    (h.trace x t ht).trans (k.trace x t ht).symm

end Chronos

end TensorOS
