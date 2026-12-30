module

public import TensorOS.CoreSymmetry
public import TensorOS.SlabPositivity

@[expose] public section

/-!
# Reconstruction from compact tests and slab positivity

The input has no topology on the space of all flat tests. The shell
bound recovers continuity there. A separate smallness test on compact
packets is equivalent to the cluster axiom.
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

namespace TensorOS.CompactOS
open MeasureTheory Separated Metric
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

open ComponentData (Kernels Kinematics Clustering WightmanAxioms PointwiseLocal)
variable {X : Distributions r} {P : Data r} {B : Kernels r}

structure Axioms (P : Data r) : Prop where
  unit : UnitValue P
  invariance : Symmetries P
  positive : Positive P
  growth : Growth P

theorem axioms_iff : Axioms (restrict X) ↔ Basic X ∧ OriginalGrowth X := by
  constructor
  · intro a
    obtain ⟨e,p⟩ := symmetries_iff.mp a.invariance
    have h : Basic X := ⟨unit_iff.mp a.unit,e,(positive_iff.mp a.positive),p⟩
    exact ⟨h,(original_iff h).mp a.growth⟩
  rintro ⟨h,g⟩
  exact ⟨unit_iff.mpr h.normalized,symmetries_iff.mpr ⟨h.invariance,h.symmetry⟩,
    positive_iff.mpr h.positive,(original_iff h).mpr g⟩

theorem extension_iff : Axioms P ↔ ∃! X : Distributions r,
    @Eq (Data r) (restrict X) P ∧ Basic X ∧ OriginalGrowth X := by
  constructor
  · intro a
    obtain ⟨Y,he,hu⟩ := extend_data a.growth a.unit
    exact ⟨Y,⟨he,axioms_iff.mp (he.symm ▸ a)⟩,fun Z hz => hu Z hz.1⟩
  rintro ⟨Y,⟨h,g⟩,_⟩
  exact h ▸ axioms_iff.mpr g

def centered (P : Data r) (a : Packet r) (ha : PacketGrid.selected a) (k : ℕ) :=
  let hc : HasCompactSupport ⇑a.test := PacketGrid.compact ha
  let b := a.later k (Nat.cast_nonneg _)
  let hb : HasCompactSupport ⇑b.test :=
    hc.comp_homeomorph (Homeomorph.subRight (fun _ : Fin a.size => time k))
  let f : CoreTest a.size :=
    ⟨a.test,hc,fun _ hx => chronological_injective (a.support hx).1⟩
  let g : CoreTest (a.size+b.size) :=
    ⟨(a.pair b).val,reflected_compact hc hb,fun _ hx => chronological_injective (a.ordered b hx)⟩
  parity a.labels * P (a.word b) g - conj (P a.labels f) * P a.labels f

/-- Each selected packet is compact. The lag is a nonnegative integer. -/
def Cluster (P : Data r) :=
  ∀ (a : Packet r) (ha : PacketGrid.selected a) (j : ℕ), ∃ k : ℕ,
    (centered P a ha k).re < 1 / ((j:ℝ)+1)

lemma centered_eq (a : Packet r) (ha : PacketGrid.selected a) (k : ℕ) :
    centered (restrict X) a ha k = connected X k a a := by
  rw [connected,gap_eq X a a (Nat.cast_nonneg k)]
  rfl

theorem cluster_iff (h : Basic X) : Cluster (restrict X) ↔ E4 X := by
  rw [← h.cluster_iff zero_lt_one]
  simp only [Cluster,centered_eq,TimeSmall,mul_one]

/-- The extension and the tempered boundary are both unique. The
separate cluster test is required only for the cluster conclusion. -/
theorem reconstruct (a : Axioms P) :
    ∃! X : Distributions r, @Eq (Data r) (restrict X) P ∧ Basic X ∧ OriginalGrowth X ∧
      ∃! B : Kernels r, FullBoundary X B ∧ Kinematics B ∧ OutputGrowth B ∧ PointwiseLocal B ∧
        (Cluster P ↔ Clustering B) := by
  obtain ⟨Y,⟨he,h,g⟩,_⟩ := extension_iff.mp a
  obtain ⟨D,⟨b,k,t⟩,_⟩ := tensor_os_basic h g
  have hc : Cluster P ↔ E4 Y := he ▸ cluster_iff h
  refine ⟨Y,⟨he,h,g,D,⟨b,k,t,b.ordered.pointwise_local h,hc.trans (b.cluster_iff h)⟩,?_⟩,?_⟩
  · exact fun _ hh => hh.1.unique b
  exact fun _ hy => restrict_injective (hy.1.trans he.symm)

theorem reconstruct_clustered (a : Axioms P) (c : Cluster P) :
    ∃! X : Distributions r, @Eq (Data r) (restrict X) P ∧ Euclidean X ∧ OriginalGrowth X ∧
      ∃! B : Kernels r, FullBoundary X B ∧ WightmanAxioms B ∧ OutputGrowth B := by
  obtain ⟨Y,⟨he,h,g⟩,_⟩ := extension_iff.mp a
  have hy := h.with_cluster ((cluster_iff h).mp (he.symm ▸ c))
  exact ⟨Y,⟨he,hy,g,tensor_os_original hy g⟩,fun _ hz => restrict_injective (hz.1.trans he.symm)⟩

end TensorOS.CompactOS
