module

public import GNSFrame

@[expose] public section

/-!
# Covariance of the native spacetime packets in tensor coordinates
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

def basisKet (i : Fin n → Index (rank A)) (u : (family A).Terms i) (f : JointTest n) :=
  mcGNSState (W A r) (AperantonAudit.positive A r) n (letters A i u) ((transport n).symm f)

theorem move_basis (g : Frame) (i : Fin n → Index (rank A)) (u : (family A).Terms i)
    (f : JointTest n) :
    action A r (frames g) (basisKet A r i u f) =
      ∑ l : (family A).Terms i, nativeEntry A i l u (embedLorentzWick (linear g)) •
        basisKet A r i l (act n g f) := by
  let p := mcGNSEmbed (W A r) (AperantonAudit.positive A r)
  change action A r (translateFrame g) (p (single (letters A i u) ((transport n).symm f))) = _
  unfold p action
  rw [mcGNSPoincare_embed]
  simp only [translateFrame,borchers_action,map_sum,map_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [single,mcBorchersShift_single,acts]
  rfl

theorem move_native (g : Frame) (i : Fin n → Index (rank A)) (u : (family A).Terms i)
    (f : JointTest n) :
    action A r (frames g) (nativeKet A r (letters A i u) f) =
      ∑ l : (family A).Terms i, converted A i l u (embedLorentzWick (linear g)) •
        nativeKet A r (letters A i l) (act n g f) := by
  change action A r (frames g) ((weight θ (letters A i u))⁻¹ • basisKet A r i u f) = _
  rw [map_smul,move_basis,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [nativeKet,basisKet,converted,smul_smul,mul_assoc,
    mul_inv_cancel₀ (weight_ne _ _),mul_one]

theorem move_packed (g : Frame) (i : Fin n → Index (rank A)) (f : JointTest n) :
    action A r (frames g) (packed A r i f) =
      ∑ b : Indices i, tensorEntry (embedLorentzWick (linear g)).mat i b •
        packed A r (reindex i b) (act n g f) := by
  have hh (b : Indices i) :
      packed A r (reindex i b) (act n g f) =
      ∑ l : (family A).Terms i, (family A).coeff (reindex i b) l •
        nativeKet A r (letters A i l) (act n g f) := rfl
  change action A r _ (∑ u : (family A).Terms i, (family A).coeff i u •
    nativeKet A r (letters A i u) f) = _
  simp only [hh,map_sum,map_smul,move_native,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul,← Finset.sum_smul,lorentz_rows]

end AllSectors.GNS

#print axioms AllSectors.GNS.move_basis
#print axioms AllSectors.GNS.move_native
#print axioms AllSectors.GNS.move_packed

end AperantonAudit
