module

public import GNSCommon

@[expose] public section

/-!
# One packet unitary for the common representation and both families of closed graphs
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

open TensorOS.Cartesian
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open TensorWightman.QFT.JointVacuum (JointTest cross join_order)
open TensorWightman.QFT.Scalar.TimeFirst (conjTensorProduct pull)
open TensorWightman.QFT.ComponentData (TestPacket mixed WightmanAxioms)
open TensorOS.Separated
namespace AllSectors.GNS
variable {X : Distributions (rank A)} {B : Kernels (rank A)}
  (e : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A))

open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagTimeGap
open Aperanton.L1Translates (trS)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)
open Complex (I)
open TensorWightman.Profile
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst (front matrix ProperMatrix Mat)
open TensorWightman.QFT.JointVacuum (act)
open TensorWightman.QFT.TensorLabels (coefficient)
open Reconstruction (Cyclic)
open OperatorTheory (System)
open ComponentData (concatenate packetStar packetStar_twice packetStar_concatenate
  packetEval mixed_ordered concatenate_assoc vacuum_left vacuum_right)
open JointVacuum (tensor tensorLeft)

structure Agreement (Y : System (rank A)) (U : Y.E ≃ₗᵢ[ℂ] H A r) : Prop where
  packets : ∀ a, U (Y.packet a) = packetKet A r a
  vacuum : U Y.S.Ω = AperantonAudit.vacuum A r
  frames : ∀ g v, U (Y.S.U g v) = action A r (GNS.frames g) (U v)
  borchers : ∀ x, U x ∈ Domain A r ↔ x ∈ Y.borchers
  cartesian : ∀ p x y, (x,y) ∈ (Y.packetOperator p).closure.graph ↔
    (U x,U y) ∈ (smeared A r p).closure.graph
  channels : ∀ {n} (a : Fin n → FullChannelIdx4D) f x y,
    (x,y) ∈ (asSystem A Y a f).closure.graph ↔
      (U x,U y) ∈ (operator A r (block a f)).closure.graph

theorem equivalent {Y : System (rank A)} {U : Y.E ≃ₗᵢ[ℂ] H A r}
    (hu : ∀ a, U (Y.packet a) = packetKet A r a) : Agreement A r Y U :=
  ⟨hu,ground A r hu,poincare A r hu,domain_iff A r hu,graphs A r hu,
    fun {_} => native_graphs A r hu⟩

include e in
theorem any_system (Y : System (rank A)) (b : FullBoundary X B) (h : Basic X)
    (hy : Y.Matches B) : ∃! U : Y.E ≃ₗᵢ[ℂ] H A r, Agreement A r Y U := by
  obtain ⟨U,hU,uniq⟩ := system A r e Y b h hy
  exact ⟨U,equivalent A r hU,fun V hV => uniq V hV.packets⟩

include e in
/-- The same unitary implements both operator comparisons and the
Euclidean state comparison. -/
theorem complete (w : WightmanAxioms B) (h : Basic X) (b : FullBoundary X B) :
    ∃! U : w.reconstruct.Space ≃ₗᵢ[ℂ] H A r,
      Agreement A r (OperatorTheory.reconstruct w) U ∧
      (∀ a : CompactOS.Chain (rank A),
        unitary A r (U (Physical.packet b.ordered h.positive w a.packet)) = states A a) ∧
      ∀ s : ℝ, 0 ≤ s → ∀ z, unitary A r (U (w.reconstruct.data.heat s z)) =
        evolution A s (unitary A r (U z)) := by
  obtain ⟨U,⟨hU,hp,_,_,hs⟩,_⟩ := square A r e w h b
  have hu := equivalent A r (Y := OperatorTheory.reconstruct w) hU
  refine ⟨U,⟨hu,hp,hs⟩,fun V hV => ?_⟩
  exact (any_system A r e _ b h (OperatorTheory.onCore_matches w.represents)).unique hV.1 hu

end AllSectors.GNS

#print axioms AllSectors.GNS.equivalent
#print axioms AllSectors.GNS.any_system
#print axioms AllSectors.GNS.complete

end AperantonAudit
