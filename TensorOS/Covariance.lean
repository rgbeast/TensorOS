module

public import TensorOS.Transport

@[expose] public section

/-!
# From Euclidean motions to proper orthochronous Poincaré covariance

The one-variable identity theorem only needs analyticity along the
real axis of the orbit. Euclidean covariance supplies an accumulating
set of equalities on the imaginary axis. A second uniqueness argument
on the Wick slice then gives the result on the whole tube.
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
open Complex (I)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {F : AnalyticData.Family r}

theorem axis_identity {f : ℂ → ℂ} {c : ℂ} {V : Set ℂ} (ho : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (hv : ∀ s : ℝ, (s : ℂ) ∈ V)
    (he : ∀ᶠ s : ℝ in 𝓝 0, f (s * I) = c) (s : ℝ) : f s = c := by
  have h := (hf.analyticOnNhd ho).mono (range_subset_iff.mpr hv)
  exact h.eqOn_of_preconnected_of_mem_closure
    (analyticOnNhd_const (v := c)) (isPreconnected_range Complex.continuous_ofReal)
    ⟨0, Complex.ofReal_zero⟩ (Multi.direction_accumulation Complex.I_ne_zero he) ⟨s, rfl⟩

lemma Orbit.imag_germ (p : Orbit) (hc : EuclideanCovariant (euclideanTrace F))
    (i : Fin n → Index r) {x : Events n} (hx : x ∈ chronological n) :
    ∀ᶠ s : ℝ in 𝓝 0, p.pull F i (wick x) (s * I) = F i (wick x) := by
  have h0 : (0:ℂ) ∈ p.region (wick x) := by
    simpa only [Complex.ofReal_zero] using p.real_inside (wick_mem.mpr hx) 0
  have hl : Tendsto (fun s : ℝ => (s : ℂ) * I) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.mul_apply, Complex.ofReal_zero, zero_mul] using! (Complex.continuous_ofReal.mul (continuous_const (y := I))).tendsto 0
  filter_upwards [hl.eventually ((p.region_open _).eventually_mem h0)] with s hs
  apply mul_left_cancel₀ (factors_ne i)
  rw [p.pull_imag]
  apply hc _ (p.rotation_proper _) _ _ _ hx
  rw [← wick_mem, ← p.action_imag]
  exact hs

theorem wick_covariant (hf : Holomorphic F) (hc : EuclideanCovariant (euclideanTrace F))
    (g : Frame) (i : Fin n → Index r) {x : Events n} (hx : x ∈ chronological n) :
    Forward.frameSum g (fun b => ∏ k, TensorLabels.coefficient (i k) (b k) g.lin)
      (fun b : Indices i => F (reindex i b)) (wick x) = F i (wick x) := by
  obtain ⟨p, rfl⟩ := Orbit.endpoint g
  rw [← p.pull_real]
  exact axis_identity (p.region_open _) (p.pull_diff hf i _)
    (p.real_inside (wick_mem.mpr hx)) (p.imag_germ hc i hx) 1

/-- Arbitrarily many fields, each in a tensor power of its own rank.
No hypothesis of Minkowski covariance or of a spectral representation. -/
theorem covariance (hf : Holomorphic F) (hc : EuclideanCovariant (euclideanTrace F)) :
    AnalyticData.Covariant F := by
  intro n g i z hz
  let c := fun b : Indices i => ∏ k, TensorLabels.coefficient (i k) (b k) g.lin
  let A := fun b : Indices i => F (reindex i b)
  have hd : DifferentiableOn ℂ (Forward.frameSum g c A) (domain (afterFirst n)) :=
    DifferentiableOn.fun_sum (u := Finset.univ)
      (A := fun b w => c b * A b (Forward.frameMap g w)) fun b _ =>
        ((hf _).comp (Forward.frame_differentiable g n).differentiableOn
          (Forward.frame_domain g)).const_mul _
  exact wick_unique hd (hf i) (fun _ hx => wick_covariant hf hc g i hx) hz

/-- When tempered boundary values have also been obtained, the same
law holds for the Wightman distributions in the TensorWightman interface. -/
theorem boundary_covariance {B : ComponentData.Kernels r}
    (h : AnalyticData.Represents F B) (hc : EuclideanCovariant (euclideanTrace F)) :
    ∀ n, ComponentData.CovariantAt B n :=
  h.covariant_iff.mp (covariance (fun _ => (h _).extension.holomorphic) hc)

end TensorOS
