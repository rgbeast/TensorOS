module

public import TensorOS.MeshScore

@[expose] public section

/-!
# Bounded scores characterize the OS II factorial estimate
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

open RealDiagonal RealDiagonal.Mesh

variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {cap : ℕ → ℕ}

/-- The exact readings enter only through one integer at each finite
species set and resolution. -/
def growthScore (P : ProbeFamily) (S : Distributions r) (cap : ℕ → ℕ)
    (T : Set Tag) (k : ℕ) := score T k (digit P S cap k)

theorem bounded_scores_iff (h : Basic S) (P : ProbeFamily) (hc : Tendsto cap atTop atTop) :
    (∀ T : Set Tag, T.Finite → ∃ a, ∀ k, growthScore P S cap T k ≤ a) ↔ OriginalGrowth S := by
  rw [← all_levels_iff h P hc]
  constructor
  · intro g T ht
    obtain ⟨a,ha⟩ := g T ht
    exact ⟨a,a,fun k => (score_le_iff _ _ _ _).mp (ha k)⟩
  · intro g T ht
    obtain ⟨C,b,hb⟩ := g T ht
    refine ⟨max C b,fun k => (score_le_iff _ _ _ _).mpr ?_⟩
    exact fun e he => (hb k e he).trans
      (threshold_mono he (le_max_left _ _) (le_max_right _ _))

/-- Failure has a single finite witness alphabet. Its score diverges
along the full sequence of levels. -/
theorem growth_failure_iff (h : Basic S) (P : ProbeFamily) (hc : Tendsto cap atTop atTop) :
    ¬ OriginalGrowth S ↔
      ∃ T : Set Tag, T.Finite ∧ Tendsto (growthScore P S cap T) atTop atTop := by
  constructor
  · intro g
    by_contra hn
    apply g
    refine (cofinal_levels_iff h P hc).mp ?_
    intro T ht
    have hh : ¬ Tendsto (growthScore P S cap T) atTop atTop :=
      fun h' => hn ⟨T,ht,h'⟩
    rw [tendsto_atTop] at hh
    obtain ⟨a,ha⟩ := not_forall.mp hh
    have hl : ∃ᶠ k in atTop, growthScore P S cap T k < a := by
      simpa only [Filter.Frequently, not_lt] using ha
    exact ⟨a,a,hl.mono fun k hk => (score_le_iff _ _ _ _).mp hk.le⟩
  · rintro ⟨T,ht,hu⟩ g
    obtain ⟨a,ha⟩ := (bounded_scores_iff h P hc).mpr g T ht
    obtain ⟨k,hk⟩ := (hu.eventually (eventually_gt_atTop a)).exists
    exact (ha k).not_gt hk

/-- A noisy table may use a different alphabet size. No error restriction
is imposed outside the finite sets of entries used in a test. -/
theorem perturbed_scores_iff (h : Basic S) (P : ProbeFamily) (hc : Tendsto cap atTop atTop)
    {size : ℕ → ℕ} (Z : ∀ k, Entry r → Fin (size k + 1))
    (he : ∀ T : Set Tag, T.Finite → ∃ D : ℕ, ∀ k, ∀ e ∈ entries r T k,
      (Z k e).val ≤ (digit P S cap k e).val + D ∧
      (digit P S cap k e).val ≤ (Z k e).val + D) :
    (∀ T : Set Tag, T.Finite → ∃ a, ∀ k, score T k (Z k) ≤ a) ↔ OriginalGrowth S := by
  rw [← bounded_scores_iff h P hc]
  constructor
  · intro g T ht
    obtain ⟨D,hD⟩ := he T ht
    obtain ⟨a,ha⟩ := g T ht
    exact ⟨a+D,fun k => (score_stable fun e hm => (hD k e hm).2).trans
      (Nat.add_le_add_right (ha k) _)⟩
  · intro g T ht
    obtain ⟨D,hD⟩ := he T ht
    obtain ⟨a,ha⟩ := g T ht
    exact ⟨a+D,fun k => (score_stable fun e hm => (hD k e hm).1).trans
      (Nat.add_le_add_right (ha k) _)⟩

end TensorOS
