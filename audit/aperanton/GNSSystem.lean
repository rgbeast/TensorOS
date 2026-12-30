module

public import GNSTranslations

@[expose] public section

/-!
# Unitary comparison for any realization on a tensor field domain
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
open TensorWightman.QFT.JointVacuum (translate)
variable (Y : System (rank A))

include e in
theorem system (b : FullBoundary X B) (h : Basic X) (hy : Y.Matches B) :
    ∃! U : Y.E ≃ₗᵢ[ℂ] H A r, ∀ a, U (Y.packet a) = packetKet A r a := by
  have ht : Last.Total Y.packet := Y.borchers_dense
  have hg (a c : TestPacket (rank A)) :
      ⟪Y.packet a,Y.packet c⟫_ℂ = ⟪packetKet A r a,packetKet A r c⟫_ℂ := by
    rw [gram A r e b hy.axioms.kinematics h,ComponentData.mixed_ordered,hy.packet_inner]
  obtain ⟨U,hU⟩ := Gram.unitary hg ht.test (total A r).test
  refine ⟨U,hU,fun V hV => ?_⟩
  apply LinearIsometryEquiv.ext
  have he : V.toLinearIsometry.toContinuousLinearMap = U.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on ht
    rintro _ ⟨i,rfl⟩
    exact (hV i).trans (hU i).symm
  exact fun x => DFunLike.congr_fun he x

variable {Y} {U : Y.E ≃ₗᵢ[ℂ] H A r}
  (hu : ∀ a, U (Y.packet a) = packetKet A r a)
include hu

theorem ground : U Y.S.Ω = AperantonAudit.vacuum A r := by
  rw [← Y.packet_vacuum,hu,vacuum]

theorem borchers :
    Y.borchers.map U.toLinearEquiv.toLinearMap =
      LinearMap.range (mcGNSEmbed (W A r) (AperantonAudit.positive A r)) := by
  rw [OperatorTheory.System.borchers,Submodule.map_span,← Set.range_comp,← span_eq]
  exact congrArg (fun v => Submodule.span ℂ (range v)) (funext hu)

theorem translations (x : H4) (u : Y.E) :
    U (Y.S.data.M.shift x u) = action A r ⟨front x,1⟩ (U u) := by
  let L := U.toLinearIsometry.toContinuousLinearMap
  have h : L.comp (Y.S.data.M.shift x) = (action A r ⟨front x,1⟩).comp L := by
    apply ContinuousLinearMap.ext_on (show Last.Total Y.packet from Y.borchers_dense)
    rintro _ ⟨a,rfl⟩
    change U (Y.S.data.M.shift x (Y.packet a)) = action A r ⟨front x,1⟩ (U (Y.packet a))
    rw [hu,Y.packet_translation,shift_packet]
    exact hu ⟨a.size,a.labels,translate a.size x a.test⟩
  exact DFunLike.congr_fun h u

end AllSectors.GNS

#print axioms AllSectors.GNS.system
#print axioms AllSectors.GNS.ground
#print axioms AllSectors.GNS.borchers
#print axioms AllSectors.GNS.translations

end AperantonAudit
