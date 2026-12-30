module

public import GNSSpatial

@[expose] public section

/-!
# A unitary GNS to OS map with the prescribed native states and translations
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

open TensorWightman.QFT.Scalar.TimeFirst (front)
open JointVacuum (translate)

def unitary := (compare A r).exists.choose

theorem on_state (a : Fin n → FullChannelIdx4D) (f : Test n) :
    unitary A r (mcGNSState (W A r) (AperantonAudit.positive A r) n a f) =
      nativeState A r n a f := by
  have h := (compare A r).exists.choose_spec ⟨n,a,transport n f⟩
  simpa only [original,images,ContinuousLinearEquiv.symm_apply_apply] using! h

theorem on_vacuum : unitary A r (AperantonAudit.vacuum A r) = unitVector A := by
  have h := on_state A r (Fin.elim0 : Fin 0 → _) vacTest0
  rwa [mcGNSState_zero,raw_vacuum,vacTest0_apply,one_smul,one_smul] at h

theorem on_translations (x : Spacetime4) (T : space A →L[ℂ] space A)
    (h : ∀ n (a : Fin n → FullChannelIdx4D) (f : Test n),
      nativeState A r n a (schwartzShiftN n x f) = T (nativeState A r n a f))
    (v : H A r) :
    unitary A r (action A r ⟨x,1⟩ v) = T (unitary A r v) := by
  let L := (unitary A r).toLinearIsometry.toContinuousLinearMap
  have hg : L.comp (action A r ⟨x,1⟩) = T.comp L := by
    apply ContinuousLinearMap.ext_on (native_total A r)
    rintro _ ⟨⟨n,a,f⟩,rfl⟩
    change unitary A r (action A r ⟨x,1⟩ (nativeKet A r a f)) =
      T (unitary A r (nativeKet A r a f))
    have hs := shift_native A r (front.symm x) a f
    rw [front.apply_symm_apply] at hs
    have hf := shift_test (front.symm x) f
    rw [front.apply_symm_apply] at hf
    rw [hs,nativeKet,← hf,nativeKet,map_smul,map_smul,on_state,on_state,h,map_smul]
  exact DFunLike.congr_fun hg v

theorem on_time (t : ℝ) (v : H A r) :
    unitary A r (action A r ⟨![t,0,0,0],1⟩ v) =
      osRealTime (mcOSData A.hmc_os) (-t) (unitary A r v) :=
  on_translations A r _ _ (fun _ a => raw_time A r a t) v

theorem on_space (s : Fin 3 → ℝ) (v : H A r) :
    unitary A r (action A r ⟨spaceVec s,1⟩ v) = mcSpaceOpC A.hmc_os s (unitary A r v) :=
  on_translations A r _ _ (fun _ a => raw_space A r a s) v

theorem forced {J : H A r →ₗᵢ[ℂ] space A}
    (hJ : ∀ n (a : Fin n → FullChannelIdx4D) (f : Test n),
      J (mcGNSState (W A r) (AperantonAudit.positive A r) n a f) = nativeState A r n a f) :
    J = (unitary A r).toLinearIsometry ∧ Surjective J := by
  have he : J.toContinuousLinearMap = (unitary A r).toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (original_total A r)
    rintro _ ⟨⟨n,a,f⟩,rfl⟩
    exact (hJ n a _).trans (on_state A r a _).symm
  have hu : J = (unitary A r).toLinearIsometry :=
    LinearIsometry.ext fun z => DFunLike.congr_fun he z
  exact ⟨hu,hu.symm ▸ (show Surjective (unitary A r).toLinearIsometry from
    (unitary A r).surjective)⟩

/-- The entire complexified OS Hilbert space is recovered. No cluster, simplicity
or gap assumption occurs in this theorem. -/
theorem onto :
    ∃! J : H A r ≃ₗᵢ[ℂ] space A,
      (∀ n (a : Fin n → FullChannelIdx4D) (f : Test n),
        J (mcGNSState (W A r) (AperantonAudit.positive A r) n a f) = nativeState A r n a f) ∧
      J (AperantonAudit.vacuum A r) = unitVector A ∧
      (∀ t : ℝ, ∀ v, J (action A r ⟨![t,0,0,0],1⟩ v) =
        osRealTime (mcOSData A.hmc_os) (-t) (J v)) ∧
      ∀ s : Fin 3 → ℝ, ∀ v, J (action A r ⟨spaceVec s,1⟩ v) = mcSpaceOpC A.hmc_os s (J v) := by
  refine ⟨unitary A r,⟨fun _ => on_state A r,on_vacuum A r,on_time A r,on_space A r⟩,?_⟩
  rintro J ⟨hJ,_⟩
  exact LinearIsometryEquiv.ext fun v => DFunLike.congr_fun
    (forced A r (J := J.toLinearIsometry) hJ).1 v

end AllSectors.GNS

#print axioms AllSectors.GNS.on_state
#print axioms AllSectors.GNS.on_vacuum
#print axioms AllSectors.GNS.on_translations
#print axioms AllSectors.GNS.on_time
#print axioms AllSectors.GNS.on_space
#print axioms AllSectors.GNS.forced
#print axioms AllSectors.GNS.onto

end AperantonAudit
