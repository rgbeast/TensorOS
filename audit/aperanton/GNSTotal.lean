module

public import GNSPoint

@[expose] public section

/-!
# The actual boundary states used by the multichannel isometry are total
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

open JointVacuum (PositionPacket)

def images (p : PositionPacket FullChannelIdx4D) :=
  nativeState A r p.size p.labels ((transport p.size).symm p.test)

theorem annihilate (v : space A) (hv : ∀ p, ⟪v,images A r p⟫_ℂ = 0)
    (a : Fin n → FullChannelIdx4D) (f : Test n) :
    ⟪v,nativeState A r n a f⟫_ℂ = 0 := by
  have hh := hv ⟨n,a,transport n f⟩
  simpa only [images,ContinuousLinearEquiv.symm_apply_apply] using! hh

theorem zero_point (v : space A) (hv : ∀ p, ⟪v,images A r p⟫_ℂ = 0)
    {x : Events (m+1)} (hx : x ∈ positiveTimes (m+1)) (i : Fin (m+1) → Index (rank A)) :
    ⟪v,atPoint A r x i⟫_ℂ = 0 := by
  have ht (a : Fin (m+1) → FullChannelIdx4D) :=
    tube_zero A r a v (annihilate A r v hv a) hx
  simp only [atPoint,Cartesian.Family.combine,inner_sum,inner_smul_right,untwist,ht,mul_zero,
    Finset.sum_const_zero]

theorem images_total : Last.Total (images A r) := by
  apply Reeh.total_of_inner
  intro v hv
  obtain ⟨Y,⟨t,h,_,D,⟨b,_⟩,_⟩,_⟩ := CompactOS.reconstruct (strong A r)
  obtain ⟨U,⟨hu,ho,_⟩,_⟩ := AllSectors.unitary A (t.trans (fixed_part A r)) h
  have hd := Physical.state_total b.ordered h.positive
  obtain ⟨z,rfl⟩ := U.surjective v
  rw [map_eq_zero_iff _ U.injective]
  apply hd.test
  rintro ⟨n,i,x,hx⟩
  rw [← U.inner_map_map,← inner_conj_symm]
  suffices eq : ⟪U z,U (E2.state h.positive ⟨n,i,x,hx⟩)⟫_ℂ = 0 by rw [eq,map_zero]
  cases n with
  | zero =>
    rw [state_empty A h b i x hx,ho]
    have ha := annihilate A r _ hv (Fin.elim0 : Fin 0 → _) vacTest0
    rwa [raw_vacuum,vacTest0_apply,one_smul] at ha
  | succ m =>
    rw [point A r h hu b hx i]
    exact zero_point A r _ hv hx i

def original (p : PositionPacket FullChannelIdx4D) :=
  mcGNSState (W A r) (AperantonAudit.positive A r) p.size p.labels
    ((transport p.size).symm p.test)

theorem original_total : Last.Total (original A r) := by
  apply (native_total A r).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  exact Submodule.smul_mem _ (weight θ p.labels)⁻¹
    (Submodule.subset_span (mem_range_self p))

theorem compare :
    ∃! J : H A r ≃ₗᵢ[ℂ] space A, ∀ p, J (original A r p) = images A r p := by
  have hg (p q : PositionPacket FullChannelIdx4D) :
      ⟪original A r p,original A r q⟫_ℂ = ⟪images A r p,images A r q⟫_ℂ :=
    (raw_gram A r p.labels q.labels _ _).symm
  have ht := original_total A r
  obtain ⟨U,hU⟩ := Gram.unitary hg ht.test (images_total A r).test
  refine ⟨U,hU,fun V hV => ?_⟩
  apply LinearIsometryEquiv.ext
  have he : V.toLinearIsometry.toContinuousLinearMap = U.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on ht
    rintro _ ⟨i,rfl⟩
    exact (hV i).trans (hU i).symm
  exact fun x => DFunLike.congr_fun he x

end AllSectors.GNS

#print axioms AllSectors.GNS.annihilate
#print axioms AllSectors.GNS.zero_point
#print axioms AllSectors.GNS.images_total
#print axioms AllSectors.GNS.original_total
#print axioms AllSectors.GNS.compare

end AperantonAudit
