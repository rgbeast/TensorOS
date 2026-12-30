module

public import TensorOS.RayCalculus

@[expose] public section

/-!
# Tempered limits and uniform estimates along parallel rays

Adapted from TensorWightman v1.0.0, RayEstimates and RayBoundary.
Only the one-dimensional boundary estimates and the uniform boundedness
principle for Schwartz functionals are needed.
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
open MeasureTheory JointVacuum Forward
variable {n : ℕ} {G H : ComplexPoints n → ℂ} {y : RealPoints n} {T : Functional n}
namespace ParallelRays

variable {ι : Type} {G : ι → ComplexPoints n → ℂ}

theorem equation (ha : ∀ i, OnRay (G i) y) :
    BoundaryPowers.Equation (fun i => evaluate (G i) y) (along y) :=
  fun i f _ hs => (ha i).derivative f hs

theorem limits (h : RayBound G y) (ha : ∀ i, OnRay (G i) y)
    (i : ι) (f : Test n) :
    ∃ z, Tendsto (evaluate (G i) y f) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨_,hb⟩ := h.growth
  exact hb.limits (equation ha) i f

theorem bounded (h : RayBound G y) (ha : ∀ i, OnRay (G i) y)
    (f : Test n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i s, 0 < s → s ≤ 1 → ‖evaluate (G i) y f s‖ ≤ B := by
  obtain ⟨_,hb⟩ := h.growth
  simpa only [pow_zero,div_one] using! hb.bounded (equation ha) f

theorem error (h : RayBound G y) (ha : ∀ i, OnRay (G i) y)
    (f : Test n) {b : ι → ℂ}
    (hw : ∀ i, Tendsto (evaluate (G i) y f) (𝓝[>] 0) (𝓝 (b i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, 0 < t → t ≤ 1 → ‖evaluate (G i) y f t - b i‖ ≤ C * t := by
  obtain ⟨_,hb⟩ := h.growth
  exact hb.error (equation ha) f hw

theorem tempered (h : RayBound G y) (ha : ∀ i, OnRay (G i) y) (i : ι) : ∃! T, FullTrace (G i) y T := by
  classical
  choose w hw using limits h ha i
  have hd (s : ℝ) (hs : 0 < s) := (ha i).density hs
  let B (s : ℝ) : Test n →L[ℂ] ℂ := if hs : 0 < s then (hd s hs).choose else 0
  have hb (f : Test n) : Tendsto (fun s => B s f) (𝓝[>] 0) (𝓝 (w f)) := by
    apply (hw f).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [show B s = (hd s hs').choose by simp [B,hs']]
    exact ((hd s hs').choose_spec f).symm
  obtain ⟨U,hU⟩ := Schwartz.weak_functional B hb
  let T := U.comp (transport n).symm.toContinuousLinearMap
  have ht : FullTrace (G i) y T := by
    intro f
    change Tendsto _ _ (𝓝 (U ((transport n).symm (transport n f))))
    rw [(transport n).symm_apply_apply,hU]
    exact hw f
  exact ⟨T,ht,fun _ k => k.unique ht⟩

end ParallelRays

end TensorOS
