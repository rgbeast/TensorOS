module

public import GNSTrace

@[expose] public section

/-!
# The comparison sends Wightman point states to the native Cartesian combinations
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
include hu

theorem packed_value (i : Fin n → Index (rank A)) (v : w.reconstruct.Space)
    (f : JointTest n) :
    ⟪unitary A r (U v),unitary A r (packed A r i f)⟫_ℂ =
      factors i * entry A w v i f := by
  have hh := hu ⟨n,i,f⟩
  change U _ = (factors i)⁻¹ • packed A r i f at hh
  have hv : ⟪U v,U ((OperatorTheory.reconstruct w).packet ⟨n,i,f⟩)⟫_ℂ = entry A w v i f :=
    (U.inner_map_map v _).trans (entry_apply A w v i f).symm
  rw [LinearIsometryEquiv.inner_map_map,← hv,hh,inner_smul_right,mul_inv_cancel_left₀ (factors_ne i)]

theorem joint_kernel (i : Fin (m+1) → Index (rank A)) (v : w.reconstruct.Space) :
    EqOn (fun z => ⟪unitary A r (U v),jointTube A r i z⟫_ℂ)
      (fun z => factors i * Forward.kernel univ (entry A w v i) z) (domain univ) := by
  have ht := joint_trace A r i (unitary A r (U v))
  simp_rw [packed_value A r w hu] at ht
  have hs := supported_entry A w v i
  have hy := ramp_mem (m := m) timeAxisEta_mem_forwardCone4D
  exact ht.unique (trace_scale (hs.extension.trace hy) (factors i)) hy
    (joint_hol A r i _) (hs.extension.holomorphic.const_mul _)

theorem physical_point (i : Fin (m+1) → Index (rank A)) {x : Events (m+1)}
    (hx : x ∈ positiveTimes (m+1)) :
    unitary A r (U (Physical.vector w ⟨m+1,i,x,hx⟩)) = atPoint A r x i := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨u,rfl⟩ := (unitary A r).surjective z
  obtain ⟨v,rfl⟩ := U.surjective u
  have he := joint_kernel A r w hu i v (wick_domain hx)
  dsimp only at he
  rw [joint_wick,entry_point A w v i hx] at he
  rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,he]

end AllSectors.GNS

#print axioms AllSectors.GNS.packed_value
#print axioms AllSectors.GNS.joint_kernel
#print axioms AllSectors.GNS.physical_point

end AperantonAudit
