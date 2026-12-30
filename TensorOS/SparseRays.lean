module

public import TensorOS.LocalWindow
public import TensorOS.CompactProbes

@[expose] public section

/-!
# Detection of analytic germs along a sequence of shrinking balls

If samples on an analytic ray are bounded by C times the step raised to
unbounded orders, the first nonzero Taylor coefficient cannot exist.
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
open MeasureTheory Metric
open scoped NNReal
variable {n : ℕ}
namespace Laplace.Germ

lemma vanishing {φ : ℝ → ℂ} (hφ : AnalyticAt ℝ φ 0)
    {u : ℕ → ℝ} (hp : ∀ k, 0 < u k) (hu : Tendsto u atTop (𝓝 0))
    {C : ℝ} (hc : 0 ≤ C) (he : ∃ᶠ k in atTop, ‖φ (u k)‖ ≤ C * u k ^ (k+1)) :
    ∀ᶠ t in 𝓝 (0:ℝ), φ t = 0 := by
  by_contra hn
  obtain ⟨m,g,hg,hz,hf⟩ := hφ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hlt : ∀ᶠ k in atTop, C * u k < ‖g (u k)‖ :=
    (hu.const_mul C).eventually_lt (hg.continuousAt.norm.tendsto.comp hu)
      (by simpa using norm_pos_iff.mpr hz)
  obtain ⟨k,h3,hk,h1,h2,h4⟩ := (he.and_eventually ((eventually_ge_atTop m).and
    ((hu.eventually (gt_mem_nhds zero_lt_one)).and
    ((hu.eventually hf).and hlt)))).exists
  rw [h2,sub_zero,norm_smul,Real.norm_of_nonneg (pow_nonneg (hp k).le _)] at h3
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (hp k).le (le_of_lt h1) (Nat.succ_le_succ hk)) hc
  apply (not_le_of_gt (mul_lt_mul_of_pos_left h4 (pow_pos (hp k) m)))
  rw [show u k ^ m * (C * u k) = C * u k ^ (m+1) by ring]
  exact h3.trans hh

variable {x y : Events n} {f : Events n → ℂ}

def ray (x y : Events n) (t : ℝ) := x + t • (y-x)

lemma on_segment (hx : x ∈ chronological n) (hy : y ∈ chronological n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ray x y t ∈ chronological n := by
  have hm := Window.convex n hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rwa [show ray x y t = (1-t) • x + t • y by unfold ray; module]

lemma endpoint (hx : x ∈ chronological n) (hy : y ∈ chronological n)
    (hf : AnalyticOnNhd ℝ f (chronological n)) {u : ℕ → ℝ}
    (hp : ∀ k, 0 < u k) (hu : Tendsto u atTop (𝓝 0))
    {C : ℝ} (hc : 0 ≤ C)
    (he : ∃ᶠ k in atTop, ‖f (ray x y (u k))‖ ≤ C * u k ^ (k+1)) : f y = 0 := by
  have ha : AnalyticOnNhd ℝ (f ∘ ray x y) (Icc (0:ℝ) 1) := by
    refine hf.comp ?_ (fun _ ht => on_segment hx hy ht)
    intro t _
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h0 := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hv := vanishing (ha _ h0) hp hu hc he
  have h := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    analyticOnNhd_const isPreconnected_Icc h0 hv h1
  simpa [ray] using h

end Laplace.Germ

end TensorOS
