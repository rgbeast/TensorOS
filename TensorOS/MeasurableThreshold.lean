module

public import TensorOS.ChangeStep
public import TensorOS.MeasurableRange

@[expose] public section

/-!
# Measurability of the sharp variational threshold on families of Euclidean data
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
open MeasureTheory Separated
open JointVacuum (JointTest)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {X : Type*} [MeasurableSpace X]
    {B : X → Kernels r} {S : X → Distributions r}
open scoped ENNReal

namespace Threshold
variable {s : ℝ}

lemma envelope_gt {D : Distributions r} (h : Basic D) (hs : 0 < s) (l : ℝ) :
    l < envelope D s ↔ l < 0 ∨ ∃ a : Packet r, PacketGrid.selected a ∧ l < ratio D s a := by
  rw [envelope,lt_csSup_iff ⟨1,bounded h hs⟩ (nonempty D s)]
  simp only [values,mem_insert_iff,mem_image,mem_ofPred_eq]
  constructor
  · rintro ⟨_,rfl|⟨a,ha,rfl⟩,hl⟩
    · exact Or.inl hl
    · exact Or.inr ⟨a,ha,hl⟩
  · rintro (hl|⟨a,ha,hl⟩)
    · exact ⟨0,Or.inl rfl,hl⟩
    · exact ⟨_,Or.inr ⟨a,ha,rfl⟩,hl⟩

variable [Countable Tag] (h : SchwingerMeasurable S) (b : ∀ x, Basic (S x)) (hs : 0 < s)
include h b hs

theorem envelope_measurable : Measurable (fun x => envelope (S x) s) := by
  apply measurable_of_Ioi
  intro l
  change MeasurableSet {x | l < envelope (S x) s}
  have he : {x | l < envelope (S x) s} =
      {_x : X | l < 0} ∪ ⋃ a ∈ {a : Packet r | PacketGrid.selected a}, {x | l < ratio (S x) s a} := by
    ext x
    simp only [mem_ofPred,mem_union,mem_iUnion,exists_prop,envelope_gt (b x) hs]
  rw [he]
  apply MeasurableSet.union (measurableSet_lt measurable_const measurable_const)
  exact MeasurableSet.biUnion PacketGrid.selected_countable fun a _ =>
    measurableSet_lt measurable_const ((h.connected_re a s).div (h.connected_re a 0))

theorem measurable : Measurable (fun x => energy (S x) s) := by
  have he := envelope_measurable h b hs
  exact Measurable.ite (measurableSet_eq_fun he measurable_const)
    measurable_const (he.log.neg.div_const s).ennreal_ofReal

end Threshold

theorem reconstruct_with_gap {D : Distributions r} :
    (Basic D ∧ SampleBound D ∧ 0 < Threshold.energy D 1) ↔
      ∃! C : Kernels r, FullBoundary D C ∧
        ∃ w : WightmanAxioms C, ∃ μ : ℝ, 0 < μ ∧ EnergyGap w μ := by
  constructor
  · rintro ⟨h,g,hp⟩
    obtain ⟨z,hz,he⟩ := exists_between hp
    have ht := he.trans_le le_top
    have hm := ENNReal.toReal_pos hz.ne' ht.ne
    have hg : GridGap D 1 z.toReal :=
      (Threshold.energy_iff h zero_lt_one _).mpr (by rw [ENNReal.ofReal_toReal ht.ne]; exact he.le)
    obtain ⟨C,⟨a,w,u⟩,_⟩ := (gap_correspondence zero_lt_one hm).mp ⟨h,g,hg⟩
    exact ⟨C,⟨a,w,_,hm,u⟩,fun _ k => k.1.unique a⟩
  · rintro ⟨C,⟨a,w,μ,hm,hu⟩,_⟩
    have h := sample_correspondence.mpr ⟨C,⟨a,w⟩,fun _ k => k.1.unique a⟩
    exact ⟨h.1.basic,h.2,(ENNReal.ofReal_pos.mpr hm).trans_le
      ((Threshold.physical a w zero_lt_one μ).mp hu)⟩

end TensorOS
