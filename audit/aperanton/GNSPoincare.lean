module

public import GNSActionBasis

@[expose] public section

/-!
# Full Poincaré intertwining on every matching physical system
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

open OperatorTheory (System)

theorem wick_matrix (g : Frame) :
    (embedLorentzWick (linear g)).mat = TensorOS.conjugate (liftMat (matrix g.lin)) := by
  have h : wickDiag = TensorOS.D := by
    apply congrArg Matrix.diagonal
    funext j
    fin_cases j <;> simp [multiplier]
  have k : unwickDiag = TensorOS.Dinv := by
    rw [← Matrix.one_mul unwickDiag,← TensorOS.inv_left,Matrix.mul_assoc,← h,
      wickDiag_mul_unwickDiag,Matrix.mul_one]
  change unwickDiag * liftMat (matrix g.lin) * wickDiag = _
  rw [h,k]
  rfl

theorem coefficients (g : Frame) (i : Fin n → Index (rank A)) (b : Indices i) :
    (factors i)⁻¹ * tensorEntry (embedLorentzWick (linear g)).mat i b =
      (∏ k, TensorLabels.coefficient (i k) (b k) g.lin) * (factors (reindex i b))⁻¹ := by
  rw [wick_matrix,← tensorEntry_frame]
  unfold tensorEntry factors Wightman.Multiplet.phase
  rw [← Finset.prod_inv_distrib,← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp only [reindex]
  erw [← Finset.prod_inv_distrib,← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [conjugate_entry,mul_comm _ (_ * _),mul_assoc,
    mul_inv_cancel₀ (multiplier_ne _),mul_one,mul_comm]

theorem move_component (g : Frame) (i : Fin n → Index (rank A)) (f : JointTest n) :
    action A r (frames g) (componentKet A r i f) =
      ∑ b : Indices i, (∏ k, TensorLabels.coefficient (i k) (b k) g.lin) •
        componentKet A r (reindex i b) (act n g f) := by
  simp only [componentKet,map_smul,move_packed,Finset.smul_sum,smul_smul,coefficients]

/-- The packet comparison intertwines the entire proper orthochronous
Poincaré action, including the boosts. -/
theorem poincare {Y : System (rank A)} {U : Y.E ≃ₗᵢ[ℂ] H A r}
    (hu : ∀ a, U (Y.packet a) = packetKet A r a) (g : Frame) (u : Y.E) :
    U (Y.S.U g u) = action A r (frames g) (U u) := by
  let L := U.toLinearIsometry.toContinuousLinearMap
  have h : L.comp (Y.S.U g) = (action A r (frames g)).comp L := by
    apply ContinuousLinearMap.ext_on (show Last.Total Y.packet from Y.borchers_dense)
    rintro _ ⟨a,rfl⟩
    change U (Y.S.U g (Y.packet a)) = action A r (frames g) (U (Y.packet a))
    simp only [Y.packet_covariance,map_sum,map_smul,hu,packetKet,move_component]
  exact DFunLike.congr_fun h u

end AllSectors.GNS

#print axioms AllSectors.GNS.wick_matrix
#print axioms AllSectors.GNS.coefficients
#print axioms AllSectors.GNS.move_component
#print axioms AllSectors.GNS.poincare

end AperantonAudit
