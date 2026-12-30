module

public import GNSSquare

@[expose] public section

/-!
# Transport of the Poincaré action to the original reflection space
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

/-- Conjugation of the native representation, defined on the whole OS space. -/
def representation (g : PoincareProper4D) : space A →L[ℂ] space A :=
  (unitary A r).toLinearIsometry.toContinuousLinearMap.comp ((action A r g).comp
    (unitary A r).symm.toLinearIsometry.toContinuousLinearMap)

theorem evaluate (g : PoincareProper4D) (v : H A r) :
    representation A r g (unitary A r v) = unitary A r (action A r g v) := by
  change unitary A r (action A r g ((unitary A r).symm (unitary A r v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem laws :
    representation A r 1 = ContinuousLinearMap.id ℂ (space A) ∧
    (∀ g h, representation A r (g*h) = (representation A r g).comp (representation A r h)) ∧
    (∀ g, representation A r g (unitVector A) = unitVector A) ∧
    (∀ g x y, ⟪representation A r g x,representation A r g y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
    (∀ v, Continuous (fun a : Spacetime4 => representation A r ⟨a,1⟩ v)) := by
  have hL := mcLorentzAlg_laws A (mcSystemTubeKernel_differentiableOn A r)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound A r) (mcSystemTubeKernel_bridge A r)
  have hB := boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel A r)
    (mcSystemTubeKernel_differentiableOn A r)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound A r)
  have hU := mcGNSPoincare_laws (W A r) (AperantonAudit.positive A r) hB.2.2 (mcLorentzAlg A)
    hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1
  have hid : action A r 1 = _ := hU.1
  have hmul : ∀ g h, action A r (g*h) = (action A r g).comp (action A r h) := hU.2.1
  have hv : ∀ g, action A r g (AperantonAudit.vacuum A r) = AperantonAudit.vacuum A r :=
    hU.2.2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext x : 1
    obtain ⟨v,rfl⟩ := (unitary A r).surjective x
    rw [evaluate,hid]
    rfl
  · intro g h
    ext x : 1
    obtain ⟨v,rfl⟩ := (unitary A r).surjective x
    rw [ContinuousLinearMap.comp_apply,evaluate,evaluate,evaluate,hmul]
    rfl
  · intro g
    rw [← on_vacuum A r,evaluate,hv]
  · intro g x y
    obtain ⟨v,rfl⟩ := (unitary A r).surjective x
    obtain ⟨w,rfl⟩ := (unitary A r).surjective y
    rw [evaluate,evaluate,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map]
    exact hU.2.2.2.1 g v w
  · intro x
    obtain ⟨v,rfl⟩ := (unitary A r).surjective x
    simp only [evaluate]
    exact (unitary A r).continuous.comp (hU.2.2.2.2.2.2 v)

theorem pure_translation (x : Spacetime4) (z : space A) :
    representation A r ⟨x,1⟩ z =
      osRealTime (mcOSData A.hmc_os) (-x 0) (mcSpaceOpC A.hmc_os (fun j => x j.succ) z) := by
  have he : (⟨x,1⟩ : PoincareProper4D) =
      ⟨![x 0,0,0,0],1⟩ * (⟨spaceVec (fun j => x j.succ),1⟩ : PoincareProper4D) := by
    refine PoincareProper4D.ext ?_ (one_mul _).symm
    change x = ![x 0,0,0,0] + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) _
    rw [Matrix.one_mulVec]
    funext j
    fin_cases j <;> simp [spaceVec] <;> rfl
  obtain ⟨v,rfl⟩ := (unitary A r).surjective z
  rw [he,(laws A r).2.1,ContinuousLinearMap.comp_apply,evaluate,evaluate,on_time,on_space]

theorem boost_conjugation (L : ProperOrthochronousLorentz4) (x : Spacetime4) :
    (representation A r ⟨0,L⟩).comp (representation A r ⟨x,1⟩) =
      (representation A r ⟨Matrix.mulVec L.mat x,1⟩).comp (representation A r ⟨0,L⟩) := by
  rw [← (laws A r).2.1,← (laws A r).2.1]
  congr 1
  refine PoincareProper4D.ext ?_ ((mul_one L).trans (one_mul L).symm)
  change 0 + Matrix.mulVec L.mat x = Matrix.mulVec L.mat x + Matrix.mulVec _ 0
  rw [zero_add,Matrix.mulVec_zero,add_zero]

end AllSectors.GNS

#print axioms AllSectors.GNS.evaluate
#print axioms AllSectors.GNS.laws
#print axioms AllSectors.GNS.pure_translation
#print axioms AllSectors.GNS.boost_conjugation

end AperantonAudit
