module

public import GNSSpace
public import TensorWightman.TranslationCores

@[expose] public section

/-!
# Spacetime translations in the two physical packet conventions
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


open TensorWightman.Profile
open TensorWightman.QFT.JointVacuum (translate)
open TensorWightman.QFT.Scalar.TimeFirst (front chart)

def action : PoincareProper4D → H A r →L[ℂ] H A r :=
  mcGNSPoincare (W A r) (AperantonAudit.positive A r)
    (boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel A r)
      (mcSystemTubeKernel_differentiableOn A r)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound A r)).2.2
    (mcLorentzAlg A)
    (mcLorentzAlg_laws A (mcSystemTubeKernel_differentiableOn A r)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound A r) (mcSystemTubeKernel_bridge A r)).2.2.2.2.1

lemma shift_test (x : H4) (f : JointTest n) :
    schwartzShiftN n (front x) ((transport n).symm f) =
      (transport n).symm (translate n x f) := by
  apply SchwartzMap.ext
  intro y
  change f ((chart n).symm (y - fun _ => front x)) = f (fun i => (chart n).symm y i - x)
  rw [map_sub]
  congr 1
  funext i
  exact congrArg ((chart n).symm y i - ·) (front.symm_apply_apply x)

lemma shift_native (x : H4) (a : Fin n → FullChannelIdx4D) (f : JointTest n) :
    action A r ⟨front x,1⟩ (nativeKet A r a f) =
      nativeKet A r a (translate n x f) := by
  classical
  rw [nativeKet,map_smul,nativeKet]
  congr 1
  let w : MCWordIdx FullChannelIdx4D := ⟨n,a⟩
  let p := mcGNSEmbed (W A r) (AperantonAudit.positive A r)
  change action A r _ (p (DFinsupp.single w ((transport n).symm f))) =
    p (DFinsupp.single w ((transport n).symm (translate n x f)))
  have idL := (mcLorentzAlg_laws A (mcSystemTubeKernel_differentiableOn A r)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound A r) (mcSystemTubeKernel_bridge A r)).1
  unfold p action
  rw [mcGNSPoincare_embed]
  dsimp only
  rw [idL,LinearMap.id_apply,mcBorchersShift_single,← shift_test]

theorem shift_component (x : H4) (i : Fin n → Index (rank A)) (f : JointTest n) :
    action A r ⟨front x,1⟩ (componentKet A r i f) =
      componentKet A r i (translate n x f) := by
  simp only [componentKet,packed,Cartesian.Family.combine,map_smul,map_sum,shift_native]

theorem shift_packet (x : H4) (a : TestPacket (rank A)) :
    action A r ⟨front x,1⟩ (packetKet A r a) =
      packetKet A r ⟨a.size,a.labels,translate a.size x a.test⟩ :=
  shift_component A r x a.labels a.test

end AllSectors.GNS

#print axioms AllSectors.GNS.shift_test
#print axioms AllSectors.GNS.shift_native
#print axioms AllSectors.GNS.shift_component
#print axioms AllSectors.GNS.shift_packet

end AperantonAudit
