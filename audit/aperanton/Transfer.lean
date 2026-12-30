module

public import SectorActions

@[expose] public section

/-!
# Comparison without a common-extension hypothesis

All mixed words on the three ordinary tensor sectors are allowed.
The assumptions here are those of the selected external construction,
including its time-reflection law.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ClaySpecSmearedField4D Aperanton.LatticeGaugeModel4D
open Aperanton.OSGlobalPoincareGroupLaw4D Aperanton.OSRealTime
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open TensorWightman TensorWightman.QFT TensorOS TensorOS.CompactOS
open TensorWightman.QFT.Scalar.TimeFirst (Test Events square spaceSq transport)
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.ComponentData (Indices reindex Kernels Kinematics)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace AperantonAudit

variable {n m : ℕ} {Tag : Type} {ρ : Tag → ℕ}
  {S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ : FullChannelIdx4D → ℝ} {σ : Index ρ → FullChannelIdx4D}
  (A : MCTensorSO4System S M θ)
  (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)

include A r in
theorem compact_axioms : CompactOS.Axioms (input M channel) :=
  ⟨input_unit A channel,input_symmetries A,input_positive A r (channel_parity A),
    input_growth A channel⟩

include A r in
theorem flat_extension :
    ∃! X : Distributions rank, Agrees M channel X ∧ Basic X ∧ OriginalGrowth X := by
  simp only [← restrict_iff]
  exact extension_iff.mp (compact_axioms A r)

/-- The boundary is the external distribution itself, in the transported coordinates.
The extension of the Euclidean data to all flat tests is unique. -/
theorem reconstruction :
    ∃! X : Distributions rank, Agrees M channel X ∧ Basic X ∧ OriginalGrowth X ∧
      FullBoundary X (projected A r channel) ∧ Kinematics (projected A r channel) ∧
      OutputGrowth (projected A r channel) ∧ ComponentData.PointwiseLocal (projected A r channel) ∧
      (E4 X ↔ ComponentData.Clustering (projected A r channel)) := by
  obtain ⟨Y,⟨e,h,g⟩,hu⟩ := flat_extension A r
  obtain ⟨b,k,t,hc⟩ := three_sectors A r e h
  exact ⟨Y,⟨e,h,g,b,k,t,b.ordered.pointwise_local h,hc⟩,fun Z hz =>
    hu Z ⟨hz.1,hz.2.1,hz.2.2.1⟩⟩

theorem clustering :
    Cluster (input M channel) ↔ ComponentData.Clustering (projected A r channel) := by
  obtain ⟨Y,⟨e,h,_,_,_,_,_,hc⟩,_⟩ := reconstruction A r
  rw [← restrict_iff.mpr e]
  exact (cluster_iff h).trans hc

theorem analytic_identity (i : Fin (m+1) → Index rank) :
    EqOn (liftKernel A r (channel ∘ i)) (AnalyticData.canonical (projected A r channel) i)
      (tube (m+1)) := by
  obtain ⟨Y,⟨e,_,_,b,_⟩,_⟩ := reconstruction A r
  obtain ⟨F,h,u⟩ := b.ordered
  have ht := tube_agreement A r e h (represented_holomorphic u) i
  simp only [(channel_compatible θ).unit,one_mul] at ht
  exact ht.trans (u i).agrees

theorem tangential_boundary (i : Fin (m+1) → Index rank) (f : Test (m+1)) :
    Tendsto (fun y : Events (m+1) =>
      ∫ x, f x * liftKernel A r (channel ∘ i) (Forward.point x y))
      (𝓝[Forward.Directions (afterFirst (m+1))] 0) (𝓝 (W A r (m+1) (channel ∘ i) f)) := by
  obtain ⟨Y,⟨e,h,_⟩,_⟩ := flat_extension A r
  exact unrestricted_limit A r e h i f

#print axioms compact_axioms
#print axioms flat_extension
#print axioms reconstruction
#print axioms clustering
#print axioms analytic_identity
#print axioms tangential_boundary

end AperantonAudit
