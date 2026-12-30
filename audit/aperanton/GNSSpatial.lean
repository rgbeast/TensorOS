module

public import GNSTotal

@[expose] public section

/-!
# Spatial translations of the actual multichannel boundary vectors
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

theorem spatial_vacuum (s : Fin 3 → ℝ) : mcSpaceOpC A.hmc_os s (unitVector A) = unitVector A := by
  have he : mcWickVec A.hmc_os (phase θ) (mcVac FullChannelIdx4D) = unitVector A :=
    mcVac_wickVec_eq_osVacuumC _ _
  rw [← he,(mcSpaceOpC_laws A.hmc_os (phase θ)).2.1,mcVac_stransChain]

theorem add_vector (x : Events (m+1)) (s η : Spacetime4) (ε : ℝ) :
    stateTubeDiff m η ε (x + fun _ => s) = shiftSlot0 m s (stateTubeDiff m η ε x) := by
  funext j μ
  cases j using Fin.cases with
  | zero => simp [stateTubeDiff,shiftSlot0];ring
  | succ i => simp [stateTubeDiff,shiftSlot0,minkowskiTubeDiff,Fin.tail]

theorem spatial_tube (a : Fin (m+1) → FullChannelIdx4D) (s : Fin 3 → ℝ)
    {z : ComplexPoints (m+1)} (hz : z ∈ ForwardTubeSet (m+1)) :
    mcSpaceOpC A.hmc_os s (nativeTube A r m a z) =
      nativeTube A r m a (shiftSlot0 m (spaceVec s) z) :=
  spaceOp_mcTubeStateKernel A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A) m a s hz

theorem integrable_smear (a : Fin (m+1) → FullChannelIdx4D) (f : Test (m+1))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => f x • nativeTube A r m a (stateTubeDiff m timeAxisEta ε x)) := by
  have hR : 0 < ε * ‖timeAxisEta‖ + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hε.le (norm_nonneg _)) one_pos
  obtain ⟨C,M,p,hC,hB⟩ := mcTubeStateKernel_poly_le A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A) m a _ hR
  exact (integrable_and_norm_mcGenStateTubePairing_le m (raw_hol A r a)
    hR hC hB timeAxisEta_mem_forwardCone4D hε (le_add_of_nonneg_right zero_le_one) f).1

theorem spatial_pair (a : Fin (m+1) → FullChannelIdx4D) (s : Fin 3 → ℝ)
    (f : Test (m+1)) {ε : ℝ} (hε : 0 < ε) :
    mcGenStateTubePairing m (nativeTube A r m a) timeAxisEta ε
      (schwartzShiftN (m+1) (spaceVec s) f) = mcSpaceOpC A.hmc_os s
      (mcGenStateTubePairing m (nativeTube A r m a) timeAxisEta ε f) := by
  let y : Events (m+1) := fun _ => spaceVec s
  let F := fun x => schwartzShiftN (m+1) (spaceVec s) f x •
    nativeTube A r m a (stateTubeDiff m timeAxisEta ε x)
  refine (integral_add_right_eq_self F y).symm.trans ?_
  refine Eq.trans ?_ ((mcSpaceOpC A.hmc_os s).integral_comp_comm (integrable_smear A r a f hε))
  apply integral_congr_ae
  filter_upwards with x
  change f (x+y-y) • nativeTube A r m a (stateTubeDiff m timeAxisEta ε (x+y)) = _
  rw [add_sub_cancel_right,map_smul,spatial_tube A r a s
    (stateTubeDiff_mem_forwardTube timeAxisEta_mem_forwardCone4D hε x)]
  exact congrArg (fun w => f x • nativeTube A r m a w) (add_vector x (spaceVec s) _ _)

theorem raw_space (a : Fin n → FullChannelIdx4D) (s : Fin 3 → ℝ) (f : Test n) :
    nativeState A r n a (schwartzShiftN n (spaceVec s) f) =
      mcSpaceOpC A.hmc_os s (nativeState A r n a f) := by
  cases n with
  | zero =>
    rw [raw_vacuum,raw_vacuum,map_smul,spatial_vacuum]
    congr 1
    exact congrArg f (Subsingleton.elim _ _)
  | succ m =>
    have h := ((mcSpaceOpC A.hmc_os s).continuous.tendsto _).comp (raw_limit A r a f)
    refine tendsto_nhds_unique ((raw_limit A r a (schwartzShiftN _ (spaceVec s) f)).congr' ?_) h
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact spatial_pair A r a s f hε

end AllSectors.GNS

#print axioms AllSectors.GNS.spatial_vacuum
#print axioms AllSectors.GNS.add_vector
#print axioms AllSectors.GNS.spatial_tube
#print axioms AllSectors.GNS.integrable_smear
#print axioms AllSectors.GNS.spatial_pair
#print axioms AllSectors.GNS.raw_space

end AperantonAudit
