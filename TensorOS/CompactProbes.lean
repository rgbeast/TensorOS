module

public import TensorOS.PacketSums
public import TensorOS.OrderedAnalyticity

@[expose] public section

/-!
# Compact point probes with prescribed joint accuracy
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
namespace Sampling
open Metric
open MeasureTheory
open scoped InnerProductSpace NNReal
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {n m : ℕ} {x : Events n} {y : Events m} {δ : ℝ}
open JointVacuum (join_order)

structure Spot (x : Events n) (δ : ℝ) extends LocalTest n where
  normalized : Probe f
  size : tsupport ⇑f ⊆ closedBall x δ

theorem exists_spot (hx : x ∈ positiveTimes n) (hd : 0 < δ) : Nonempty (Spot x δ) := by
  obtain ⟨f,hf,hs⟩ := probes ((positiveTimes_open _).mem_nhds hx)
  obtain ⟨k,hk⟩ := (hf.shrink _ (closedBall_mem_nhds _ hd)).exists
  exact ⟨⟨⟨f k,(hf.probe k).compact,hs k⟩,hf.probe k,hk⟩⟩

def spot (hx : x ∈ positiveTimes n) (hd : 0 < δ) : Spot x δ :=
  Classical.choice (exists_spot hx hd)

lemma close_glue {a : Events n} {b : Events m} (ha : a ∈ closedBall x δ)
    (hb : b ∈ closedBall y δ) : glue a b ∈ closedBall (glue x y) δ := by
  have he : glue a b - glue x y = glue (a-x) (b-y) := by
    funext k
    cases k using Fin.addCases <;> simp [glue,join_order]
  rw [mem_closedBall,dist_eq_norm,he]
  rw [mem_closedBall,dist_eq_norm] at ha hb
  exact glue_radius ha hb

lemma Spot.close (p : Spot x δ) (q : Spot y δ) :
    tsupport ⇑(reflectedProduct p.f q.f) ⊆ closedBall (glue x y) δ := by
  intro z hz
  have hh := reflected_support hz
  simpa only [glue_first_second] using close_glue (p.size hh.1) (q.size hh.2)

lemma compact_lipschitz {U K : Set (Events n)} (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {f : Events n → ℂ} (hf : AnalyticOnNhd ℝ f U) :
    ∃ ε > 0, ∃ C : ℝ≥0, LipschitzOnWith C f (cthickening ε K) := by
  obtain ⟨ε,he,hh⟩ := hk.exists_cthickening_subset_open ho hs
  refine ⟨ε,he,LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk.cthickening ?_⟩
  intro x hx
  obtain ⟨C,V,hV,hc⟩ := ((hf x (hh hx)).contDiffAt (n := 1)).exists_lipschitzOnWith
  exact ⟨C,V,mem_nhdsWithin_of_mem_nhds hV,hc⟩

lemma probe_error {U : Set (Events n)} {f : Events n → ℂ} {g : Test n} (ho : IsOpen U)
    (hc : ContinuousOn f U) (hg : Probe g) (hs : tsupport ⇑g ⊆ U)
    {L : ℝ} (hb : ∀ y ∈ tsupport ⇑g, ‖f y - f x‖ ≤ L) :
    ‖(∫ y, f y * g y) - f x‖ ≤ L := by
  have hi := pairing_integrable ho hc hg.compact hs
  have hj := g.continuous.integrable_of_hasCompactSupport (μ := volume) hg.compact
  have he : (∫ y, f x * g y) = f x := by rw [integral_const_mul,hg.total,mul_one]
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← integral_sub hi (hj.const_mul (f x))]
  have hm : (∫ y, L * ‖g y‖) = L := by rw [integral_const_mul,hg.mass,mul_one]
  refine (norm_integral_le_of_norm_le (hj.norm.const_mul L) ?_).trans_eq hm
  filter_upwards with y
  rw [← sub_mul,norm_mul]
  by_cases hy : g y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_right (hb y (subset_tsupport _ hy)) (norm_nonneg _)

end Sampling

end TensorOS
