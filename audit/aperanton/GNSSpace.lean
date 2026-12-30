module

public import GNSGram

@[expose] public section

/-!
# Identification of the physical packet completion before clustering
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


open Reconstruction

theorem native_mem (a : Fin n → FullChannelIdx4D) (f : Test n) :
    mcGNSState (W A r) (AperantonAudit.positive A r) n a f ∈
      Submodule.span ℂ (range (packetKet A r)) := by
  rw [decode]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨n,source A t,transport n f⟩,rfl⟩)

theorem total : Last.Total (packetKet A r) := by
  apply (mcGNSState_dense (W A r) (AperantonAudit.positive A r)).mono
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨n,hv⟩ := Set.mem_iUnion.mp hv
  obtain ⟨a,f,rfl⟩ := Set.mem_iUnion.mp hv
  exact native_mem A r a f

theorem span_eq : Submodule.span ℂ (range (packetKet A r)) =
    LinearMap.range (mcGNSEmbed (W A r) (AperantonAudit.positive A r)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    unfold packetKet componentKet
    apply Submodule.smul_mem
    unfold packed Cartesian.Family.combine
    apply Submodule.sum_mem
    intro u _
    apply Submodule.smul_mem
    unfold nativeKet
    apply Submodule.smul_mem
    exact ⟨DFinsupp.single
      (⟨p.size,A.basisChan ∘ (family A).word p.labels u⟩ : MCWordIdx FullChannelIdx4D)
        ((transport p.size).symm p.test),rfl⟩
  rintro _ ⟨φ,rfl⟩
  have hsum : φ = ∑ w ∈ φ.support, DFinsupp.single w (φ w) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
  rw [hsum,map_sum]
  exact Submodule.sum_mem _ fun w _ => native_mem A r w.2 (φ w)

theorem zero_word (i : Fin 0 → Index (rank A)) (f : JointTest 0) :
    componentKet A r i f = f 0 • AperantonAudit.vacuum A r := by
  let : Unique ((family A).Terms i) := by
    unfold Cartesian.Family.Terms Choices
    infer_instance
  rw [componentKet,packed,Cartesian.Family.combine,Fintype.sum_unique,native_vacuum]
  have hc : (family A).coeff i default = 1 := by
    unfold Cartesian.Family.coeff amplitude
    exact Finset.prod_of_isEmpty _
  have hw : factors i = 1 := Finset.prod_of_isEmpty _
  rw [hc,hw,inv_one,one_smul,one_smul]

theorem vacuum : packetKet A r (ComponentData.vacuum (rank A)) =
    AperantonAudit.vacuum A r := by
  unfold packetKet ComponentData.vacuum
  dsimp only
  rw [zero_word,JointVacuum.empty_product,one_smul]

include e in
theorem completion (b : FullBoundary X B) (k : Kinematics B) (h : Basic X) :
    ∃! U : k.data.positive.realize.Space ≃ₗᵢ[ℂ] H A r,
      ∀ a, U (k.data.positive.realize.vectors.ket a) = packetKet A r a := by
  let d : EuclideanStates.ReflectionData (TestPacket (rank A)) :=
    ⟨mixed B,(matrix_iff _).mpr k.data.positive⟩
  exact d.comparison (packetKet A r) (total A r) (gram A r e b k h)

end AllSectors.GNS

#print axioms AllSectors.GNS.native_mem
#print axioms AllSectors.GNS.total
#print axioms AllSectors.GNS.span_eq
#print axioms AllSectors.GNS.zero_word
#print axioms AllSectors.GNS.vacuum
#print axioms AllSectors.GNS.completion

end AperantonAudit
