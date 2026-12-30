module

public import AllSigns

@[expose] public section

/-!
# The tempered family depends only on the native vacuum readings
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

open Aperanton.LorentzForwardTube4D Matrix
open Aperanton.ContinuumO4Restoration4D
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
open TensorOS.Cartesian
namespace AllSectors

open TensorOS.Separated
open Aperanton.OffDiagTubePolyBoundAndLocality4D

theorem tested_kernel (a : Fin (m+1) → FullChannelIdx4D)
    (f : ZeroTest (m+1)) (hc : HasCompactSupport ⇑f.val)
    (hs : tsupport ⇑f.val ⊆ chronological (m+1)) :
    (∫ x, liftKernel A r a (wick x) * f.val x) =
      weight θ a * M _ a ⟨f.val,(test_iff _).mpr
        ⟨hc,fun _ ht => chronological_injective (hs ht)⟩⟩ := by
  let g : OffDiagSchwartzSubmodule (m+1) :=
    ⟨f.val,(test_iff _).mpr ⟨hc,fun _ ht => chronological_injective (hs ht)⟩⟩
  have ho : ∀ x, g.val x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 :=
    fun x hx j => sub_pos.mpr ((show StrictMono (fun k => x k 0) from
      hs (subset_tsupport ⇑f.val hx)) (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
  refine Eq.trans ?_ (ordered A r m a g ho).2.symm
  apply integral_congr_ae
  filter_upwards with x
  rw [liftKernel,same_wick,mul_comm]

variable {N : Lift.Family} {Z : Lift.ScalarPart} {η : FullChannelIdx4D → ℝ}
  (C : MCTensorSO4System Z N η)
  (d : Lift.Covariance N η)
  (e : mcOSData A.hmc_os = mcOSData C.hmc_os)

include e

theorem intrinsic_tube (a : Fin (m+1) → FullChannelIdx4D) :
    EqOn (liftKernel A r a) (liftKernel C d a) (tube (m+1)) := by
  have h := lift_holomorphic A r a
  have g := lift_holomorphic C d a
  apply wick_unique h g
  have he : EqOn (fun x => liftKernel A r a (wick x)) (fun x => liftKernel C d a (wick x))
      (chronological (m+1)) := by
    refine TensorOS.recover (chronological_open _) (fun _ => chronological_injective)
      (h.continuousOn.comp (wick_continuous _).continuousOn (fun _ hx => wick_mem.mpr hx))
      (g.continuousOn.comp (wick_continuous _).continuousOn (fun _ hx => wick_mem.mpr hx)) ?_
    intro f hc hs
    rw [tested_kernel A r a f hc hs,tested_kernel C d a f hc hs]
    have hp := phase_independent A C ((datum_iff A C).mp e) a
    rw [(fixed_iff A).mpr r,(fixed_iff C).mpr d] at hp
    exact hp _
  exact fun x hx => he hx

theorem intrinsic_value (a : Fin n → FullChannelIdx4D) (f : Test n) :
    W A r n a f = W C d n a f := by
  cases n with
  | zero =>
    rw [(boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel A r)
        (mcSystemTubeKernel_differentiableOn A r)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound A r)).1 a f,
      (boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel C d)
        (mcSystemTubeKernel_differentiableOn C d)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound C d)).1 a f]
  | succ m =>
    have hη := timeAxisEta_mem_forwardCone4D
    have ht := heights_mem hη m
    apply tendsto_nhds_unique (boundary A r m a _ hη f)
    apply (boundary C d m a _ hη f).congr'
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    apply integral_congr_ae
    filter_upwards with x
    have hu := intrinsic_tube A r C d e a (Forward.point_mem x (Forward.directions_smul ht hε))
    simp only [liftKernel,same_height] at hu
    rw [hu]

theorem intrinsic : W A r = W C d := by
  funext n a
  exact ContinuousLinearMap.ext (intrinsic_value A r C d e a)

omit e in
theorem intrinsic_project (u : ∀ Q, mcKern M θ (mcVac _) Q = mcKern N η (mcVac _) Q) :
    W (canonical A) (covariance A) = W (canonical C) (covariance C) := by
  refine intrinsic _ _ _ _ ?_
  rw [unchanged A,unchanged C]
  exact (datum_iff A C).mpr ((vacuum_iff A C).mp u)

end AllSectors

#print axioms AllSectors.tested_kernel
#print axioms AllSectors.intrinsic_tube
#print axioms AllSectors.intrinsic_value
#print axioms AllSectors.intrinsic
#print axioms AllSectors.intrinsic_project

end AperantonAudit
