module

public import TensorOS.DecaySpace
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# Detecting a closed subspace along a shrinking analytic arc
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Decay

open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : ℕ → H →L[ℂ] H} {d b c : ℝ} {v w : H} {a : ℕ → H}

variable {f : ℝ → H} {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Errors negligible with respect to each fixed power of the inverse lag. -/
def Accurate (a : ℕ → H) (f : ℝ → H) (c : ℝ) :=
  ∀ m : ℕ, Tendsto (fun k : ℕ => (k:ℝ)^m • (a k - f (c/k))) atTop (𝓝 0)

lemma Accurate.exact (f : ℝ → H) (c : ℝ) : Accurate (fun k => f (c/k)) f c := by
  intro m
  simp

lemma parameter (c : ℝ) : Tendsto (fun k : ℕ => c/k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem Accurate.limit (he : Accurate a f c) (hf : AnalyticAt ℝ f 0) :
    Tendsto a atTop (𝓝 (f 0)) := by
  have h := (he 0).add (hf.continuousAt.tendsto.comp (parameter c))
  simpa [Function.comp_def] using h

/-- If every convergent power rescaling of the observed component has zero
limit, that component vanishes on a whole neighborhood of the centre. -/
theorem Accurate.detect (he : Accurate a f c) (hc : 0 < c) (hf : AnalyticAt ℝ f 0)
    (L : H →L[ℂ] G)
    (hu : ∀ (m : ℕ) (y : G), Tendsto (fun k : ℕ => (k:ℝ)^m • L (a k)) atTop (𝓝 y) → y = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), L (f t) = 0 := by
  let B := L.restrictScalars ℝ
  have ha : AnalyticAt ℝ (L ∘ f) 0 := (B.analyticAt _).comp hf
  by_contra hn
  obtain ⟨m,g,hg,hg₀,hh⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have ht : Tendsto (fun k : ℕ => (k:ℝ)^m • L (f (c/k))) atTop (𝓝 (c^m • g 0)) := by
    refine ((hg.continuousAt.tendsto.comp (parameter c)).const_smul (c^m)).congr' ?_
    filter_upwards [(parameter c).eventually hh,eventually_gt_atTop 0] with k hk hp
    change _ = (k:ℝ)^m • (L ∘ f) (c/k)
    rw [hk,sub_zero,smul_smul,← mul_pow,mul_div_cancel₀ _ (by positivity)]
    rfl
  have hn : Tendsto (fun k : ℕ => (k:ℝ)^m • L (a k)) atTop (𝓝 (c^m • g 0)) := by
    have h₀ := ((B.continuous.tendsto _).comp (he m)).add ht
    change Tendsto (fun k : ℕ => B ((k:ℝ)^m • (a k - f (c/k))) + (k:ℝ)^m • B (f (c/k)))
      atTop (𝓝 (B 0 + c^m • g 0)) at h₀
    simpa only [map_smul,map_sub,map_zero,smul_sub,sub_add_cancel,zero_add] using! h₀
  exact (smul_ne_zero (pow_pos hc m).ne' hg₀) (hu m _ hn)

variable [CompleteSpace H]

theorem Laws.detect (h : Laws R) (hd : 0 < d) (he : Accurate a f c) (hc : 0 < c)
    (hf : AnalyticAt ℝ f 0) (hr : Rate R d a) :
    ∀ᶠ t in 𝓝 (0:ℝ), Steps R d (f t) := by
  let S := space h hd
  let P := S.starProjection
  let Q := ContinuousLinearMap.id ℂ H - P
  have hp (x : H) : P x ∈ S := S.starProjection_apply_mem x
  have hv : Rate R d (fun k => Q (a k)) :=
    hr.sub hd (fun _ => hp _) ((P.continuous.tendsto _).comp (he.limit hf))
  have hu (m : ℕ) (y : H) (ht : Tendsto (fun k : ℕ => (k:ℝ)^m • Q (a k)) atTop (𝓝 y)) :
      y = 0 := by
    have hy : y ∈ S := h.of_rate hd ht (hv.scale hd m)
    have h₀ : P y = 0 := by
      refine tendsto_nhds_unique ((P.continuous.tendsto _).comp ht) ?_
      refine tendsto_const_nhds.congr fun k => Eq.symm ?_
      change (P.restrictScalars ℝ) ((k:ℝ)^m • Q (a k)) = 0
      rw [map_smul]
      change _ • P (a k - P (a k)) = 0
      rw [map_sub,show P (P _) = P (a k) from Submodule.starProjection_eq_self_iff.mpr
        (hp (a k)),sub_self,smul_zero]
    exact (Submodule.starProjection_eq_self_iff.mpr hy).symm.trans h₀
  filter_upwards [he.detect hc hf Q hu] with t ht
  have ht : f t = P (f t) := sub_eq_zero.mp ht
  exact ht.symm ▸ hp (f t)

end TensorOS.Decay
