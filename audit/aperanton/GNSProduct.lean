module

public import GNSPoincare

@[expose] public section

/-!
# A total set of vectors with norm-continuous Poincaré orbits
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
open TensorWightman.QFT.Corr (SpaceTest)
open TensorWightman.QFT.JointVacuum (product product_ext product_continuous act_product)

def assemble (i : Fin n → Index (rank A)) : JointTest n →L[ℂ] H A r :=
  (factors i)⁻¹ • ∑ u : (family A).Terms i, (family A).coeff i u •
    ((weight θ (letters A i u))⁻¹ • ((mcGNSState (W A r)
        (AperantonAudit.positive A r) n (letters A i u)).comp
        (transport n).symm.toContinuousLinearMap))

lemma assemble_apply (i : Fin n → Index (rank A)) (f : JointTest n) :
    assemble A r i f = componentKet A r i f := by
  simp only [assemble,_root_.smul_apply,_root_.sum_apply]
  rfl

abbrev Elementary := Σ n : ℕ, (Fin n → Index (rank A)) × (Fin n → SpaceTest)

def elementary (p : Elementary A) := componentKet A r p.2.1 (product p.2.2)

theorem elementary_total : Last.Total (elementary A r) := by
  apply Reeh.total_of_inner
  intro v hv
  refine (total A r).test v ?_
  rintro ⟨n,i,f⟩
  have he : (innerSL ℂ v).comp (assemble A r i) = 0 := by
    apply JointVacuum.product_ext
    intro p
    rw [ContinuousLinearMap.comp_apply,assemble_apply]
    exact hv ⟨n,i,p⟩
  change ⟪componentKet A r i f, v⟫_ℂ = 0
  rw [← inner_conj_symm,← assemble_apply]
  have hz : ⟪v, assemble A r i f⟫_ℂ = 0 := DFunLike.congr_fun he f
  rw [hz,map_zero]

theorem elementary_continuous (p : Elementary A) :
    Continuous (fun g : Frame => action A r (frames g) (elementary A r p)) := by
  rcases p with ⟨n,i,f⟩
  have hc : Continuous (fun g : Frame => act n g (product f)) := by
    simp_rw [act_product]
    exact (product_continuous n).comp (continuous_pi fun k => Frame.continuous_test (f k))
  simp only [elementary,move_component]
  apply continuous_finsetSum
  intro b _
  simp_rw [← assemble_apply]
  exact (continuous_finsetProd _ fun k _ =>
    (TensorLabels.coefficient_continuous (i k) (b k)).comp Frame.continuous_lin).smul
      ((assemble A r (reindex i b)).continuous.comp hc)

end AllSectors.GNS

#print axioms AllSectors.GNS.assemble_apply
#print axioms AllSectors.GNS.elementary_total
#print axioms AllSectors.GNS.elementary_continuous

end AperantonAudit
