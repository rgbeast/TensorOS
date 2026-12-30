module

public import GNSCoordinates

@[expose] public section

/-!
# The original analytic state and boundary packet maps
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

abbrev phase (θ : FullChannelIdx4D → ℝ) := fullWickPhase4D (canonicalWickPhaseInr θ)

theorem phase_norm (θ : FullChannelIdx4D → ℝ) (a : FullChannelIdx4D) : ‖phase θ a‖ = 1 :=
  (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ) a).1

include A in
theorem phase_dual (a : FullChannelIdx4D) : star (phase θ a) * (θ a : ℂ) = phase θ a :=
  (star_fullWickPhase4D_mul_theta_eq A.hθ_tag A.hθ_dichot a).1

abbrev nativeTube := mcTubeStateKernel A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A)

abbrev nativeState := mcOSWightmanState A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A)

theorem raw_hol (a : Fin (m+1) → FullChannelIdx4D) :
    DifferentiableOn ℂ (nativeTube A r m a) (ForwardTubeSet (m+1)) :=
  mcTubeStateKernel_differentiableOn A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A) m a

theorem raw_limit (a : Fin (m+1) → FullChannelIdx4D) (f : Test (m+1)) :
    Tendsto (fun s => mcGenStateTubePairing m (nativeTube A r m a) timeAxisEta s f)
      (𝓝[>] 0) (𝓝 (nativeState A r (m+1) a f)) :=
  tendsto_mcGenStateTubePairing m _ (raw_hol A r a) (mcTubeStateKernel_poly_le
    A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A) m a) f

theorem raw_vacuum (a : Fin 0 → FullChannelIdx4D) (f : Test 0) :
    nativeState A r 0 a f = f 0 • unitVector A := mcOSWightmanState_zero A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A) a f

theorem raw_gram (a : Fin n → FullChannelIdx4D) (b : Fin m → FullChannelIdx4D)
    (f : Test n) (g : Test m) :
    ⟪nativeState A r n a f,nativeState A r m b g⟫_ℂ =
      ⟪mcGNSState (W A r) (AperantonAudit.positive A r) n a f,
       mcGNSState (W A r) (AperantonAudit.positive A r) m b g⟫_ℂ := by
  rw [mcGNSState_inner_general]
  exact mcOSWightmanState_inner A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A) n m a b f g

theorem raw_time (a : Fin n → FullChannelIdx4D) (t : ℝ) (f : Test n) :
    nativeState A r n a (schwartzShiftN n ![t,0,0,0] f) =
      osRealTime (mcOSData A.hmc_os) (-t) (nativeState A r n a f) :=
  mcOSWightmanState_timeShift A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A) n a t f

end AllSectors.GNS

#print axioms AllSectors.GNS.phase_norm
#print axioms AllSectors.GNS.phase_dual
#print axioms AllSectors.GNS.raw_hol
#print axioms AllSectors.GNS.raw_limit
#print axioms AllSectors.GNS.raw_vacuum
#print axioms AllSectors.GNS.raw_gram
#print axioms AllSectors.GNS.raw_time

end AperantonAudit
