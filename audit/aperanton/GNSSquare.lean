module

public import GNSEquality

@[expose] public section

/-!
# Commutation of the four unitary maps on the complete reflection space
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

open TensorWightman.Tube TensorWightman.Profile
open TensorWightman.QFT.JointVacuum (relative Functional product toPosition)
open TensorWightman.QFT.TensorLabels (component)
open TensorWightman.QFT.Wightman.Multiplet renaming phase → wickPhase
open Fields (basis)
open OperatorTheory (reconstruct)
variable (w : WightmanAxioms B)


variable {U : w.reconstruct.Space ≃ₗᵢ[ℂ] H A r}
  (hu : ∀ a, U ((OperatorTheory.reconstruct w).packet a) = packetKet A r a)
  (h : Basic X) {R : E2.Space h.positive ≃ₗᵢ[ℂ] space A}
  (hr : ∀ a : CompactOS.Chain (rank A), R (E2.vector h.positive a.packet) = states A a)
  (b : FullBoundary X B)

include hu b hr in
theorem commutes (z : E2.Space h.positive) :
    unitary A r (U (Physical.unitary b.ordered h.positive w z)) = R z := by
  let L := ((Physical.unitary b.ordered h.positive w).trans U).trans (unitary A r)
  have he : L.toLinearIsometry.toContinuousLinearMap = R.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (Physical.state_total b.ordered h.positive)
    rintro _ ⟨⟨n,i,x,hx⟩,rfl⟩
    let y := E2.state h.positive ⟨n,i,x,hx⟩
    change unitary A r (U (Physical.unitary b.ordered h.positive w y)) = R y
    dsimp only [y]
    cases n with
    | zero =>
      have hg : U w.reconstruct.data.o.Ω = AperantonAudit.vacuum A r :=
        ground A r (Y := OperatorTheory.reconstruct w) hu
      have hp : Physical.unitary b.ordered h.positive w (E2.omega h.positive) =
          w.reconstruct.data.o.Ω := Physical.packet_vacuum b.ordered h.positive w
      rw [state_empty A h b i x hx,hp,hg,on_vacuum]
      change unitVector A = R (E2.vector h.positive (emptyPacket (rank A)))
      rw [← empty_packet,hr]
      exact (AllSectors.vacuum A).symm
    | succ m =>
      rw [Physical.state,physical_point A r w hu i hx,point A r h hr b hx i]
  exact DFunLike.congr_fun he z

include e b in
theorem square :
    ∃! U : w.reconstruct.Space ≃ₗᵢ[ℂ] H A r,
      (∀ a, U ((OperatorTheory.reconstruct w).packet a) = packetKet A r a) ∧
      (∀ a : CompactOS.Chain (rank A),
        unitary A r (U (Physical.packet b.ordered h.positive w a.packet)) = states A a) ∧
      U w.reconstruct.data.o.Ω = AperantonAudit.vacuum A r ∧
      (∀ x, ∀ z, U (w.reconstruct.data.M.shift x z) =
        action A r ⟨Scalar.TimeFirst.front x,1⟩ (U z)) ∧
      ∀ s : ℝ, 0 ≤ s → ∀ z, unitary A r (U (w.reconstruct.data.heat s z)) =
        evolution A s (unitary A r (U z)) := by
  let Y := OperatorTheory.reconstruct w
  have hy : Y.Matches B := OperatorTheory.onCore_matches w.represents
  obtain ⟨V,hv,unique⟩ := system A r e Y b h hy
  obtain ⟨R,⟨ha,_,hg⟩,_⟩ := AllSectors.unitary A (e.trans (fixed_part A r)) h
  have hc := commutes A r w (U := V) hv h (R := R) ha b
  refine ⟨V,⟨hv,fun a => (hc _).trans (ha a),ground A r hv,translations A r hv,?_⟩,
    fun P hp => unique P hp.1⟩
  intro s hs z
  obtain ⟨u,rfl⟩ := (Physical.unitary b.ordered h.positive w).surjective z
  rw [← Physical.heat_intertwines b.ordered h.positive w h.invariance.translation hs,
    hc,hc,hg s hs]

end AllSectors.GNS

#print axioms AllSectors.GNS.commutes
#print axioms AllSectors.GNS.square

end AperantonAudit
