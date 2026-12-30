module

public import GNSTime

@[expose] public section

/-!
# Simultaneous comparison through the Wightman realization with one time convention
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


open OperatorTheory (System)
open TensorWightman.QFT.Scalar.TimeFirst (front)

include r e

theorem physical (b : FullBoundary X B) (w : WightmanAxioms B) :
    ∃ U : w.reconstruct.Space ≃ₗᵢ[ℂ] H A r,
    ∃ V : w.reconstruct.Space ≃ₗᵢ[ℂ] space A,
      (∀ a, U ((OperatorTheory.reconstruct w).packet a) = packetKet A r a) ∧
      U w.reconstruct.data.o.Ω = AperantonAudit.vacuum A r ∧
      V w.reconstruct.data.o.Ω = unitVector A ∧
      (∀ a : CompactOS.Chain (rank A),
        V (Physical.packet b.ordered (b.axioms w).1.positive w a.packet) = states A a) ∧
      (∀ x : H4, ∀ y, U (w.reconstruct.data.M.shift x y) =
          action A r ⟨front x,1⟩ (U y)) ∧
      (∀ t, 0 ≤ t → ∀ y, V (w.reconstruct.data.heat t y) = evolution A t (V y)) ∧
      ∀ t : ℝ, ∀ y, V (w.reconstruct.data.M.shift (Last.pos (t,0)) y) =
        osRealTime (mcOSData A.hmc_os) (-t) (V y) := by
  let h := (b.axioms w).1.basic
  let Y := OperatorTheory.reconstruct w
  have hy : Y.Matches B := OperatorTheory.onCore_matches w.represents
  obtain ⟨U,hu,_⟩ := system A r e Y b h hy
  obtain ⟨R,⟨hr,ho,hg⟩,_⟩ := AllSectors.unitary A (e.trans (fixed_part A r)) h
  let P := Physical.unitary b.ordered h.positive w
  let V := P.symm.trans R
  have hv (z) : V (P z) = R z := by
    change R (P.symm (P z)) = _
    rw [P.symm_apply_apply]
  have hh (t : ℝ) (ht : 0 ≤ t) (y) :
      V (w.reconstruct.data.heat t y) = evolution A t (V y) := by
    obtain ⟨z,rfl⟩ := P.surjective y
    have hp : w.reconstruct.data.heat t (P z) =
        P (E2.heat h.positive h.invariance.translation t z) :=
      (Physical.heat_intertwines b.ordered h.positive w h.invariance.translation ht z).symm
    rw [hp,hv,hv,hg t ht]
  refine ⟨U,V,hu,ground A r hu,?_,?_,translations A r hu,hh,
    time A w.reconstruct.data V (fun t ht => hh t ht.le)⟩
  · have hp : P (E2.omega h.positive) = w.reconstruct.data.o.Ω :=
      Physical.packet_vacuum b.ordered h.positive w
    rw [← hp,hv,ho]
  exact fun a => (hv _).trans (hr a)

theorem onto_of_cluster (b : FullBoundary X B) (w : WightmanAxioms B) :
    ∃ J : H A r ≃ₗᵢ[ℂ] space A,
      J (AperantonAudit.vacuum A r) = unitVector A ∧
      ∀ t : ℝ, ∀ v, J (action A r ⟨![t,0,0,0],1⟩ v) =
        osRealTime (mcOSData A.hmc_os) (-t) (J v) := by
  obtain ⟨U,V,_,ho,hv,_,hg,_,ht⟩ := physical A r e b w
  refine ⟨U.symm.trans V,?_,?_⟩
  · change V (U.symm _) = _
    rw [← ho,U.symm_apply_apply,hv]
  intro t v
  obtain ⟨z,rfl⟩ := U.surjective v
  change V (U.symm (action A r ⟨front (Last.pos (t,0)),1⟩ (U z))) =
    osRealTime _ _ (V (U.symm (U z)))
  rw [← hg,U.symm_apply_apply,U.symm_apply_apply,ht]

end AllSectors.GNS

#print axioms AllSectors.GNS.physical
#print axioms AllSectors.GNS.onto_of_cluster

end AperantonAudit
