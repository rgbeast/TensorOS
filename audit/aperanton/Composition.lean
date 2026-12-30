module

public import Aperanton.MultiChannelGlaserBoostAndOPE4D

@[expose] public section

/-!
# Composition check for Edwin Boston III's multichannel reconstruction

This independent client is confined to the comparison audit. It imports no
TensorOS, TensorWightman or OSReconstruction declarations. Its only data are
a multichannel system and its time reflection identity. Every result below
uses the same kernel and the same tempered boundary family.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.LorentzForwardTube4D
open Aperanton.OSRealTime Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D

namespace AperantonAudit

noncomputable section

variable {S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ : FullChannelIdx4D → ℝ}
  (A : MCTensorSO4System S M θ)
  (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)

/-- The canonical tempered boundary family, including degree zero. -/
abbrev W := boundaryDistOfTubeMixed (mcSystemTubeKernel A r)
  (mcSystemTubeKernel_differentiableOn A r) (mcSystemTubeKernel_hasBoundedImTubePolyBound A r)

/-- Both halves of the Wick formula, including absolute integrability. -/
theorem ordered (m : ℕ) (a : Fin (m+1) → FullChannelIdx4D)
    (f : OffDiagSchwartzSubmodule (m+1))
    (hf : ∀ x, f.val x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) :
    let w := fullWickPhase4D (canonicalWickPhaseInr θ)
    let q := fun x => f.val x * mcSystemTubeKernel A r m a (wickDiff m x)
    Integrable q ∧ (∏ j, w (a j)) * M (m+1) a f = ∫ x, q x := by
  intro w q
  have h := mcSpaceOpC_laws A.hmc_os w
  exact mcTubeKernel_bridge_and_integrable A.hmc_os A.hPerm_mix r A.hReal_mix w
    (fun j => (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ) j).1)
    (fun j => (star_fullWickPhase4D_mul_theta_eq A.hθ_tag A.hθ_dichot j).1)
    A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    h.1 h.2.1 h.2.2.1 h.2.2.2 (mc_coneDecay A) m a f hf

/-- Approach by the same future vector in every difference. -/
theorem boundary (m : ℕ) (a : Fin (m+1) → FullChannelIdx4D) (η : Spacetime4)
    (hη : η ∈ ForwardCone4D) (f : SchwartzMap (SpacetimeN (m+1)) ℂ) :
    Tendsto (fun ε : ℝ => ∫ x, f x * mcSystemTubeKernel A r m a (minkowskiTubeDiff m η ε x))
      (𝓝[>] 0) (𝓝 (W A r (m+1) a f)) :=
  (boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel A r)
    (mcSystemTubeKernel_differentiableOn A r)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound A r)).2.1 m a η hη f

/-- Covariance on each word of basis channels, including mixed sectors. -/
theorem covariance (n : ℕ) (s : Fin n → A.SectorIdx)
    (i : ∀ k, Fin (A.secDim (s k))) (Λ : ProperOrthochronousLorentz4)
    (f : SchwartzMap (SpacetimeN n) ℂ) :
    W A r n (fun k ↦ A.basisChan ⟨s k, i k⟩) (schwartzLorentzN n Λ f) =
      ∑ j : (∀ k, Fin (A.secDim (s k))),
        (∏ k, A.M_cso4 (s k) (embedLorentzWick Λ) (j k) (i k)) *
        W A r n (fun k ↦ A.basisChan ⟨s k, j k⟩) f :=
  basis_boundary_lorentz_cov A (mcSystemTubeKernel_differentiableOn A r)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound A r) (mcSystemTubeKernel_bridge A r) n s i Λ f

/-- Spacelike interchange on all channels for general Schwartz tests. -/
theorem locality (n : ℕ) (a : Fin n → FullChannelIdx4D) (i : Fin n)
    (hi : i.val + 1 < n) (f : SchwartzMap (SpacetimeN n) ℂ)
    (hf : ∀ x, f x ≠ 0 → minkowskiSq4 (x i - x ⟨i.val + 1, hi⟩) < 0) :
    let σ := Equiv.swap i ⟨i.val + 1, hi⟩
    W A r n (a ∘ σ) (schwartzPermN n σ f) = W A r n a f :=
  mc_boundaryDist_locality A (mcSystemTubeKernel_differentiableOn A r)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound A r) (mcSystemTubeKernel_bridge A r) n a i hi f hf

theorem positive : MCBorchersPosDef (W A r) :=
  mcSystemBoundaryDist_borchersPosDef A r

abbrev H := mcGNSHilbert (W A r) (positive A r)
abbrev vacuum : H A r := mcGNSVacuum (W A r) (positive A r)

/-- No Lorentz action, auxiliary form-invariance proof or state map is an input. -/
theorem realization :
    ‖vacuum A r‖ = 1 ∧
    ∃ U : PoincareProper4D → H A r →L[ℂ] H A r,
      U 1 = ContinuousLinearMap.id ℂ (H A r) ∧
      (∀ g h, U (g * h) = (U g).comp (U h)) ∧
      (∀ g, U g (vacuum A r) = vacuum A r) ∧
      (∀ g x y, ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      (∀ x, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ x)) ∧
      (∃ J : H A r →ₗᵢ[ℂ] OSHilbertC (mcOSData A.hmc_os),
        J (vacuum A r) = osVacuumC (mcOSData A.hmc_os) ∧
        ∀ (t : ℝ) (v : H A r),
          J (U ⟨![t, 0, 0, 0], 1⟩ v) = osRealTime (mcOSData A.hmc_os) (-t) (J v)) := by
  have hB := boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel A r)
    (mcSystemTubeKernel_differentiableOn A r) (mcSystemTubeKernel_hasBoundedImTubePolyBound A r)
  have hL := mcLorentzAlg_laws A (mcSystemTubeKernel_differentiableOn A r)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound A r) (mcSystemTubeKernel_bridge A r)
  have hF := hL.2.2.2.2.1
  have hU := mcGNSPoincare_laws (W A r) (positive A r) hB.2.2 (mcLorentzAlg A)
    hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hF
  exact ⟨mcGNSVacuum_norm (W A r) (positive A r) hB.1,
    mcGNSPoincare (W A r) (positive A r) hB.2.2 (mcLorentzAlg A) hF,
    hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.2.2,
    exists_mcSystemGNS_isometry_to_OSHilbertC A r (mcLorentzAlg A) hL.1 hF⟩

end

#print axioms ordered
#print axioms boundary
#print axioms covariance
#print axioms locality
#print axioms positive
#print axioms realization

end AperantonAudit

/- Additional checks identify the statements covered by the review. -/
#print axioms Aperanton.MultiChannelOSReconstruction4D.global_so13_tensor_tube_covariance
#print axioms Aperanton.MultiChannelOSReconstruction4D.boundaryDist_tensor_lorentz_of_tube
#print axioms Aperanton.MultiChannelOSReconstruction4D.mcGNSPoincare_laws
#print axioms Aperanton.MultiChannelContinuumDischarges4D.boundedIm_tensor_lorentz_of_tube
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.boundaryDistOfTubeMixed_zero_and_shift
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mc_cone_all
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mc_coneDecay
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mcWordSys_tubeHyp
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mcTubeKernel_bridge_and_integrable
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_differentiableOn
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_hasBoundedImTubePolyBound
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_bridge
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemBoundaryDist_borchersPosDef
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.exists_mcSystemGNS_isometry_to_OSHilbertC
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.basis_tube_wick_so4
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.pseudo_stress_curv_wick_so4
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.basis_tube_lorentz_cov
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.basis_boundary_lorentz_cov
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.boundaryDist_all_slots_basis_eq
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mcLorentzAlg_laws
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.basis_locality_all
#print axioms Aperanton.MultiChannelGlaserBoostAndOPE4D.mc_boundaryDist_locality
