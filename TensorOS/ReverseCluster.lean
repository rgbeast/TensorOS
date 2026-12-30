module

public import TensorOS.SixSectors
public import TensorOS.MovingStates

@[expose] public section

/-!
# Full spatial cluster axiom for arbitrary pairs of flat joint tests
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : SectorData r)
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}

lemma sequence_in_sector {P : Point → Prop}
    (hf : ∀ R : ℝ, 0 < R → ∃ x, x 0 = 0 ∧ R^2 < spaceSq x ∧ P x) :
    ∃ (t : ℕ → Point) (U : Mat), Rotation U ∧ (∀ k, P (t k)) ∧
      (∀ k, ‖U *ᵥ t k‖ ≤ 2*(U *ᵥ t k) 0) ∧
      Tendsto (fun k => (U *ᵥ t k) 0) atTop atTop ∧
      escapes (fun k => spacePart (U *ᵥ t k)) := by
  have he : ∃ᶠ R : ℝ in atTop, ∃ p : Direction, ∃ x, P x ∧
      ‖plane p *ᵥ x‖ ≤ 2*(plane p *ᵥ x) 0 ∧ R ≤ (plane p *ᵥ x) 0 ∧
      R ≤ Cluster.margin (Last.pos (0,spacePart (plane p *ᵥ x))) := by
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    obtain ⟨x,hx,hs,hp⟩ := hf (4*R) (by positivity)
    obtain ⟨p,hu⟩ := cover x hx R hs
    exact ⟨p,x,hp,hu⟩
  obtain ⟨p,hp⟩ := frequently_exists.mp he
  choose R hR t ht hc hs hd using fun k : ℕ => frequently_atTop.mp hp k
  exact ⟨t,plane p,proper_plane p,ht,hc,
    tendsto_atTop_mono (fun k => (hR k).trans (hs k)) tendsto_natCast_atTop_atTop,
    tendsto_atTop_mono (fun k => (hR k).trans (hd k)) tendsto_natCast_atTop_atTop⟩

theorem SectorData.cluster : E4 h.S := by
  intro n m i j f g ε hε
  by_contra hf
  push Not at hf
  let P := fun t => ∃ a, Compatible f g t a ∧
    ε ≤ ‖h.S (Fin.append i j) a - h.S i f * h.S j g‖
  have hu : ∀ R : ℝ, 0 < R → ∃ x, x 0 = 0 ∧ R^2 < spaceSq x ∧ P x := by
    intro R hR
    obtain ⟨x,hx,hs,g',hg,a,ha,he⟩ := hf R hR
    exact ⟨x,hx,hs,a,compatible_of_product g' hg a ha,he⟩
  obtain ⟨t,U,hr,hp,hc,hs,hd⟩ := sequence_in_sector hu
  unfold P at hp
  choose a ha he using hp
  have ht := rotated_limit h i j hr hc hs hd ha
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  rw [dist_eq_norm] at hk
  exact (he k).not_gt hk

theorem cluster (w : WightmanAxioms B) : E4 (construct w) := (sectors w).cluster

end Reverse

end TensorOS
