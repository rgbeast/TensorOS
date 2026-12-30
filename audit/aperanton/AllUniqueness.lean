module

public import AllReadings

@[expose] public section

/-!
# The vacuum row fixes the complete real kernel, even across parity conventions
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

variable {N : Lift.Family} {Z : Lift.ScalarPart} {η : FullChannelIdx4D → ℝ}
  (C : MCTensorSO4System Z N η)

include A

theorem scalar_square (P : ListData) :
    mcKern M θ P P = ‖mcChainVec A.hmc_os P‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),inner A,projected_pair A]
  rfl

theorem vanishing {P : ListData} (hp : mcKern M θ P P = 0) (Q : ListData) :
    mcKern M θ P Q = 0 := by
  rw [scalar_square A] at hp
  have h : mcChainVec A.hmc_os P = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,← projected_pair A,← inner A,h,inner_zero_left]

include C

theorem parity_null (e : project M θ = project N η)
    (P : ListData) (hp : parity θ P.2.1 ≠ parity η P.2.1) :
    mcKern M θ P P = 0 ∧ mcKern N η P P = 0 := by
  have ht := parity_sq A P.2.1
  have hu := parity_sq C P.2.1
  have h : parity θ P.2.1 + parity η P.2.1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hp)
    linear_combination ht - hu
  have hz : mcKern M θ P P + mcKern N η P P = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,Complex.ofReal_zero,← projected_pair A,← projected_pair C,
      pair_val,pair_val,e,← add_mul,h,zero_mul]
  rw [scalar_square A,scalar_square C] at hz ⊢
  exact ⟨by nlinarith [sq_nonneg ‖mcChainVec C.hmc_os P‖],
    by nlinarith [sq_nonneg ‖mcChainVec A.hmc_os P‖]⟩

theorem kernel_iff :
    mcKern M θ = mcKern N η ↔ project M θ = project N η := by
  refine ⟨fun e => (vacuum_iff A C).mp (by rw [e]; exact fun _ => rfl),?_⟩
  intro e
  funext P Q
  by_cases h : parity θ P.2.1 = parity η P.2.1
  · apply Complex.ofReal_injective
    rw [← projected_pair A,← projected_pair C,pair_val,pair_val,e,h]
  obtain ⟨p,q⟩ := parity_null A C e P h
  rw [vanishing A p Q,vanishing C q Q]

theorem datum_iff :
    mcOSData A.hmc_os = mcOSData C.hmc_os ↔ project M θ = project N η := by
  rw [← kernel_iff A C]
  constructor
  · intro h
    have e : mcForm M θ = mcForm N η := congrArg Aperanton.OSData.S h
    funext P Q
    have t := congrArg (fun F => F (Finsupp.single P 1) (Finsupp.single Q 1)) e
    simpa only [mcForm_single,one_mul] using t
  intro h
  refine data_ext ?_ rfl rfl
  change mcForm M θ = mcForm N η
  unfold mcForm
  rw [h]

omit C in
theorem unique :
    ∃! Y : Lift.Family, ∃ (T : Lift.ScalarPart) (t : FullChannelIdx4D → ℝ)
        (D : MCTensorSO4System T Y t),
      Lift.Covariance Y t ∧ mcOSData D.hmc_os = mcOSData A.hmc_os := by
  refine ⟨project M θ,⟨_,θ,canonical A,covariance A,unchanged A⟩,?_⟩
  rintro Y ⟨T,t,D,d,e⟩
  exact ((fixed_iff D).mpr d).symm.trans ((datum_iff D A).mp e)

end AllSectors

#print axioms AllSectors.scalar_square
#print axioms AllSectors.vanishing
#print axioms AllSectors.parity_null
#print axioms AllSectors.kernel_iff
#print axioms AllSectors.datum_iff

#print axioms AllSectors.unique

end AperantonAudit
