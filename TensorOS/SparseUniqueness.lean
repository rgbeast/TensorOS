module

public import TensorOS.SparseProbes

@[expose] public section

/-!
# Shrinking packets determine every ordered real analytic trace

On each ray an arbitrary infinite subsequence suffices. The support bound
is joint in the two indices. The proof does not require tempered growth.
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

variable (x : Chamber n)
variable {A B : Events n → ℂ}

lemma read_zero (h : AnalyticOnNhd ℝ A (chronological n)) (j : ℕ)
    (hz : ∃ᶠ k in atTop, ‖∫ y, A y * (test x j k).val y‖ ≤ step x j k ^ (k+1)) :
    A (target n j).val = 0 := by
  obtain ⟨C,V,hV,hc⟩ := ((h _ x.property).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨N,hN⟩ := shrink x hV
  have ht : Tendsto (center x j) atTop (𝓝 x.val) := by
    simpa [center,ray] using! (tendsto_const_nhds (x := x.val)).add
      ((tendsto x j).smul (tendsto_const_nhds (x := (target n j).val-x.val)))
  apply endpoint x.property (target n j).property h (pos x j) (tendsto x j) (C := (C:ℝ)+1) (by positivity)
  refine (hz.and_eventually ((eventually_ge_atTop N).and (ht.eventually hV))).mono ?_
  rintro k ⟨hk,hm,hv⟩
  have hl := Sampling.probe_error (x := center x j k) (chronological_open _) h.continuousOn
    (probe x j k) (support x j k) (L := C * step x j k ^ (k+1)) (by
      intro a ha
      rw [← dist_eq_norm]
      exact (hc.dist_le_mul a (hN j k (by omega) ha) _ hv).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp (close x j k ha)) C.property))
  rw [add_mul,one_mul]
  change ‖A (center x j k)‖ ≤ _
  exact (norm_le_norm_sub_add _ (∫ y, A y * (test x j k).val y)).trans
    (add_le_add (by rwa [norm_sub_rev]) hk)

theorem determine_of_close (ha : AnalyticOnNhd ℝ A (chronological n))
    (hb : AnalyticOnNhd ℝ B (chronological n))
    (he : ∀ j, ∃ᶠ k in atTop,
      ‖(∫ y, A y * (test x j k).val y) - ∫ y, B y * (test x j k).val y‖ ≤ step x j k ^ (k+1)) :
    EqOn A B (chronological n) := by
  have hd : DenseRange (target n) := (targets_exist n).choose_spec
  suffices h : (chronological n).domRestrict A = (chronological n).domRestrict B from
    fun y hy => congrFun h ⟨y,hy⟩
  refine hd.equalizer (continuousOn_iff_continuous_domRestrict.mp ha.continuousOn)
    (continuousOn_iff_continuous_domRestrict.mp hb.continuousOn) (funext fun j => sub_eq_zero.mp ?_)
  apply read_zero x (ha.sub hb) j
  refine (he j).mono fun k hk => ?_
  simp only [Pi.sub_apply,sub_mul]
  have h := (probe x j k).compact
  rw [integral_sub (pairing_integrable (chronological_open _) ha.continuousOn h (support x j k))
    (pairing_integrable (chronological_open _) hb.continuousOn h (support x j k))]
  exact hk

theorem determine (ha : AnalyticOnNhd ℝ A (chronological n))
    (hb : AnalyticOnNhd ℝ B (chronological n))
    (he : ∀ j, ∃ᶠ k in atTop,
      (∫ y, A y * (test x j k).val y) = ∫ y, B y * (test x j k).val y) :
    EqOn A B (chronological n) := by
  apply determine_of_close x ha hb
  intro j
  refine (he j).mono fun k hk => ?_
  rw [hk,sub_self,norm_zero]
  exact pow_nonneg (pos x j k).le _

def subsample (m : ℕ → ℕ → Prop) (hm : ∀ j, ∃ᶠ k in atTop, m j k) : Determining n where
  space := Submodule.span ℂ {f | ∃ j k, m j k ∧ f = test x j k}
  determine ha hb he := determine x ha hb fun j => (hm j).mono fun k hk =>
    he _ (probe x j k).compact (support x j k) (Submodule.subset_span ⟨j,k,hk,rfl⟩)

def family (K : ℕ → ℕ) : Set (ZeroTest n) :=
  {f | ∃ j k, K j ≤ k ∧ f = test x j k}

def system (K : ℕ → ℕ) : Determining n :=
  subsample x (fun j k => K j ≤ k) (fun j => (eventually_ge_atTop (K j)).frequently)

end Laplace.Germ

end TensorOS
