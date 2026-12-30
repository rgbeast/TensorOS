module

public import GNSSpectral

@[expose] public section

/-!
# A heat intertwiner transports the boundary group with the opposite time sign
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


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (d : Last.Data E) (U : E ≃ₗᵢ[ℂ] space A)
  (hu : ∀ t, 0 < t → ∀ v, U (d.heat t v) = evolution A t (U v))

include hu

theorem holomorphic (u : E) :
    EqOn (fun z => diagonal d u (z * Complex.I))
      (fun z => ⟪U u,osEvolve (mcOSData A.hmc_os) z (U u)⟫_ℂ) right := by
  apply right_unique (imaginary_time d u)
  · exact (innerSL ℂ (U u)).differentiable.comp_differentiableOn
      ((differentiableOn_osEvolve _).clm_apply (differentiableOn_const _))
  intro t ht
  rw [at_heat d u t ht.le,← U.inner_map_map,hu t ht,osEvolve_ofReal _ ht]
  rfl

theorem time_diagonal (u : E) (t : ℝ) :
    ⟪u,d.M.shift (Last.pos (t,0)) u⟫_ℂ =
      ⟪U u,osRealTime (mcOSData A.hmc_os) (-t) (U u)⟫_ℂ := by
  have h := (tendsto_const_nhds (x := U u)).inner (𝕜 := ℂ)
    (tendsto_osEvolve_osRealTime (mcOSData A.hmc_os) (-t) (U u))
  refine tendsto_nhds_unique ((spectral_limit d u t).congr' ?_) h
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact holomorphic A d U hu u (show (⟨s,-t⟩ : ℂ) ∈ right from hs)

theorem time (t : ℝ) (u : E) :
    U (d.M.shift (Last.pos (t,0)) u) =
      osRealTime (mcOSData A.hmc_os) (-t) (U u) := by
  let V := osRealTime (mcOSData A.hmc_os) (-t)
  let T := U.symm.toLinearIsometry.toContinuousLinearMap.comp
    (V.comp U.toLinearIsometry.toContinuousLinearMap)
  have he : (d.M.shift (Last.pos (t,0))).toLinearMap = T.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro v
    change ⟪d.M.shift (Last.pos (t,0)) v,v⟫_ℂ = ⟪U.symm (V (U v)),v⟫_ℂ
    conv_rhs => rw [← U.inner_map_map,U.apply_symm_apply]
    simpa only [inner_conj_symm] using! congrArg (starRingEnd ℂ) (time_diagonal A d U hu v t)
  have hg : d.M.shift (Last.pos (t,0)) u = U.symm (V (U u)) := LinearMap.congr_fun he u
  rw [hg,U.apply_symm_apply]

end AllSectors.GNS

#print axioms AllSectors.GNS.holomorphic
#print axioms AllSectors.GNS.time_diagonal
#print axioms AllSectors.GNS.time

end AperantonAudit
