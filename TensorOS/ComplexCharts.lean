module

public import TensorOS.ChartBounds

@[expose] public section

/-!
# Rotated, permuted open tubes and their overlaps

Every complex overlap projects onto the corresponding real Wick
overlap. This permits uniqueness on every intersection, including
ones that do not meet the original ordered tube.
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
namespace Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F H : AnalyticData.Family r} {B : ComponentData.Kernels r}
variable {x : Events n} {z : ComplexPoints n}

namespace Chart
variable (p q : Chart n)

def change (p : Chart n) : ComplexPoints n →L[ℂ] ComplexPoints n :=
  (rearrangeC p.perm).comp (rotateC p.matrix n)

def region : Set (ComplexPoints n) := p.change ⁻¹' tube n

lemma region_open : IsOpen p.region := (Forward.domain_open _).preimage p.change.continuous

lemma region_convex : Convex ℝ p.region :=
  (Forward.domain_convex _).linear_preimage (p.change.toLinearMap.restrictScalars ℝ)

lemma change_wick (x : Events n) : p.change (wick x) = wick (p.place x) := by
  rw [change,ContinuousLinearMap.comp_apply,rotateC_wick,rearrangeC_wick,place]

lemma region_wick : wick x ∈ p.region ↔ x ∈ p.patch := by
  rw [region,mem_preimage,change_wick,tube,wick_mem]
  rfl

lemma project {y : Events n} (hz : wick x + Complex.I • wick y ∈ p.region) : x ∈ p.patch := by
  rw [region,mem_preimage,map_add,map_smul,change_wick,change_wick] at hz
  exact tube_project hz

def base (n : ℕ) : Chart n := ⟨1,by simp [Rotation],Equiv.refl _⟩

lemma base_place (x : Events n) : (base n).place x = x := by
  funext k
  simp [place,rearrange,move,base]

lemma base_change (z : ComplexPoints n) : (base n).change z = z := by
  obtain ⟨x,y,rfl⟩ := wick_span z
  rw [map_add,map_smul,change_wick,change_wick,base_place,base_place]

lemma base_region (n : ℕ) : (base n).region = tube n := by
  ext z
  rw [region,mem_preimage,base_change]

lemma base_patch (n : ℕ) : (base n).patch = chronological n := by
  ext x
  rw [← region_wick,base_region,tube,wick_mem]

theorem intersection_unique {f g : ComplexPoints n → ℂ}
    (hf : DifferentiableOn ℂ f (p.region ∩ q.region))
    (hg : DifferentiableOn ℂ g (p.region ∩ q.region))
    (he : ∀ x ∈ p.patch ∩ q.patch, f (wick x) = g (wick x)) :
    EqOn f g (p.region ∩ q.region) := by
  intro z hz
  obtain ⟨x,y,rfl⟩ := wick_span z
  have hx : x ∈ p.patch ∩ q.patch := ⟨p.project hz.1,q.project hz.2⟩
  have hw : wickMap n x ∈ p.region ∩ q.region := by
    rw [wickMap_apply]
    exact ⟨p.region_wick.mpr hx.1,q.region_wick.mpr hx.2⟩
  have hs : ∀ u, ∃ a b, wickMap n a + Complex.I • wickMap n b = u := by
    simp_rw [wickMap_apply]
    exact wick_span
  refine Forward.real_form_unique (p.region_open.inter q.region_open)
    (p.region_convex.inter q.region_convex) hf hg (wickMap n) hs hw ?_ hz
  filter_upwards [(p.patch_open.inter q.patch_open).eventually_mem hx] with u hu
  simp only [Function.comp_apply,wickMap_apply,he u hu]

end Chart

/-- Union of all reordered tubes transformed by Wick-conjugated SO(4). -/
def rotated (n : ℕ) : Set (ComplexPoints n) := ⋃ p : Chart n, p.region

lemma rotated_open (n : ℕ) : IsOpen (rotated n) := isOpen_iUnion fun p => p.region_open

lemma Chart.subset (p : Chart n) : p.region ⊆ rotated n := subset_iUnion _ p

lemma tube_subset (n : ℕ) : tube n ⊆ rotated n := by
  rw [← Chart.base_region]
  exact (Chart.base n).subset

lemma wick_rotated : wick x ∈ rotated n ↔ Injective x := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := mem_iUnion.mp h
    exact p.clear (p.region_wick.mp hp)
  · intro h
    obtain ⟨p,hp⟩ := Chart.cover x h
    exact p.subset (p.region_wick.mpr hp)

end Separated

end TensorOS
