module

public import TensorOS.GridGap
public import TensorOS.ClusterCriterion
public import TensorOS.CountableCriterion

@[expose] public section

/-!
# Reconstruction with a positive spectral gap

Neither E4 nor a Minkowski or holomorphic witness enters the gap
hypotheses. The zero-energy vacuum is retained in the reconstruction.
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
open ComponentData (Kernels WightmanAxioms)
open JointVacuum (Model)
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ}
variable {B : Kernels r}

structure Basic (S : Distributions r) : Prop where
  normalized : Normalized S
  invariance : E1 S
  positive : E2 S
  symmetry : E3 S

theorem Euclidean.basic (h : Euclidean S) : Basic S :=
  ⟨h.normalized,h.invariance,h.positive,h.symmetry⟩

theorem Basic.with_cluster (h : Basic S) (c : E4 S) : Euclidean S :=
  ⟨⟨h.normalized,h.invariance,h.positive,c⟩,h.symmetry⟩

theorem Basic.cluster_iff (h : Basic S) (hs : 0 < s) : TimeSmall S s ↔ E4 S :=
  timeSmall_iff h.normalized h.invariance h.positive h.symmetry hs

theorem Basic.gap_matrix (h : Basic S) (hs : 0 < s) (μ : ℝ) :
    GridGap S s μ ↔ PacketBound S s μ :=
  (gridGap_iff h.positive hs μ).trans
    (diagonal_iff h.normalized h.invariance.translation h.positive hs μ)

theorem Basic.gapped (h : Basic S) (g : GridGap S s μ) (hs : 0 < s) (hm : 0 < μ) :
    Euclidean S :=
  h.with_cluster ((h.cluster_iff hs).mp
    (((gridGap_iff h.positive hs μ).mp g).small h.invariance.translation hs hm))

def EnergyGap (w : WightmanAxioms B) (μ : ℝ) : Prop :=
  w.reconstruct.data.J.projection {p | p 3 ∈ Ioo 0 μ} = 0

theorem FullBoundary.gap (b : FullBoundary S B) (w : WightmanAxioms B)
    (hs : 0 < s) (μ : ℝ) : EnergyGap w μ ↔ GridGap S s μ := by
  have h := (b.axioms w).1
  exact (Physical.gap_iff b.ordered h.positive w h.invariance.translation hs μ).trans
    (h.basic.gap_matrix hs μ).symm

theorem FullBoundary.model_gap (b : FullBoundary S B) (w : WightmanAxioms B)
    {M : Model (TensorLabels.Space r)} (hw : ComponentData.Represents B M)
    (hs : 0 < s) (μ : ℝ) :
    M.data.J.projection {p | p 3 ∈ Ioo 0 μ} = 0 ↔ GridGap S s μ :=
  (w.transfer hw μ).trans (b.gap w hs μ)

theorem cluster_correspondence (hs : 0 < s) :
    (Basic S ∧ SampleBound S ∧ TimeSmall S s) ↔
      ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B := by
  rw [← sample_correspondence]
  exact ⟨fun ⟨h,g,c⟩ => ⟨h.with_cluster ((h.cluster_iff hs).mp c),g⟩,
    fun ⟨h,g⟩ => ⟨h.basic,g,(h.basic.cluster_iff hs).mpr h.cluster⟩⟩

theorem gap_correspondence (hs : 0 < s) (hm : 0 < μ) :
    (Basic S ∧ SampleBound S ∧ GridGap S s μ) ↔
      ∃! B : Kernels r, FullBoundary S B ∧ ∃ w : WightmanAxioms B, EnergyGap w μ := by
  constructor
  · rintro ⟨h,g,p⟩
    obtain ⟨B,⟨b,w⟩,_⟩ := sample_correspondence.mp ⟨h.gapped p hs hm,g⟩
    exact ⟨B,⟨b,w,(b.gap w hs μ).mpr p⟩,fun _ k => k.1.unique b⟩
  · rintro ⟨B,⟨b,w,p⟩,_⟩
    have h := sample_correspondence.mpr ⟨B,⟨b,w⟩,fun _ k => k.1.unique b⟩
    exact ⟨h.1.basic,h.2,(b.gap w hs μ).mp p⟩

end TensorOS
