module

public import AllForms

@[expose] public section

/-!
# A time-covariant system with the same actions, bounds, and full OS datum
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

def canonical : MCTensorSO4System (Lift.scalarPart (project M θ)) (project M θ) θ :=
  { A with
    hmc_os := mc A
    hScalar_eq := fun _ => rfl
    hReal_mix := fun _ => real_data A
    hPerm_mix := fun _ => permute A
    hShell_growth := bound A
    hToBasis_schwinger := fun _ => decomposition_project A
    hSchwinger_so4_basis := fun _ => rotation A }

theorem unchanged : mcOSData (canonical A).hmc_os = mcOSData A.hmc_os := os_data A

theorem data_eq : data (canonical A) = (family A).part (data A) := by
  funext n a
  apply LinearMap.ext
  intro f
  let g := (convertTest n).symm (turn n (convertTest n f))
  have hs := Lift.real_star (data A n a)
    (fun x => A.hReal_mix n (A.basisChan ∘ a) (convertTest n x)) g (CompactOS.mirror n f)
    (fun x => by rw [mirror_apply]; exact congrArg (conj : ℂ → ℂ) (turn_apply (convertTest n f) x).symm)
  change project M θ n (A.basisChan ∘ a) (convertTest n f) =
    (2:ℂ)⁻¹ * (data A n a f + ((family A).parityOf a : ℂ) *
      conj (data A n a (CompactOS.mirror n f)))
  rw [hs,starRingEnd_self_apply,project_apply]
  change (data A n a f + ((family A).parityOf a : ℂ) * data A n a g)/2 = _
  ring

theorem arrays_eq : @Eq (CompactOS.Data (rank A)) (arrays (canonical A))
    (hermitianPart (arrays A)) := by
  refine Eq.trans ?_ ((family A).lift_part (data A))
  exact congrArg (fun F => @Cartesian.Family.lift _ (family A) F) (data_eq A)

theorem word_project (a : Fin n → FullChannelIdx4D) :
    coreForms (project M θ) n a =
      ∑ t : Terms A a, coeff A t • hermitianPart (arrays A) (source A t) := by
  refine (core (canonical A) a).trans ?_
  change (∑ t : Terms A a, coeff A t • arrays (canonical A) (source A t)) = _
  refine Finset.sum_congr rfl fun t _ => ?_
  exact congrArg (coeff A t • ·) (congrArg
    (fun D : CompactOS.Data (rank A) => D (source A t)) (arrays_eq A))

theorem full_iff : CompactOS.Positive (arrays A) ↔ Lift.Covariance M θ := by
  refine ⟨fun p => ?_,fun h => (strong A h).positive⟩
  have w := weak A
  have t : CompactOS.Axioms (arrays A) := ⟨w.unit,w.invariance,p,w.growth⟩
  have e := part_eq_of_self_dual t.self_dual
  apply (fixed_iff A).mp
  funext n a
  apply LinearMap.ext
  intro f
  have h : coreForms (project M θ) n a = coreForms M n a := by
    rw [word_project A,core A a]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (coeff A i • ·) (congrArg
      (fun D : CompactOS.Data (rank A) => D (source A i)) e)
  exact congrArg (fun L : CoreForm n => L ((convertTest n).symm f)) h

include A

theorem native_iff :
    Reconstruction.MatrixPositive (mcPairVal M θ) ↔ Lift.Covariance M θ := by
  refine ⟨fun p => ?_,fun c => ?_⟩
  · apply (full_iff A).mp
    apply Cartesian.Family.positive_iff.mpr
    intro α s l z
    have h := p s (native A ∘ l) z
    simp only [Function.comp_apply,pair A] at h
    exact h
  have hp : Reconstruction.MatrixPositive (mcPairVal (project M θ) θ) := positive A
  rwa [(fixed_iff A).mpr c] at hp

theorem symmetric_iff :
    (∀ P Q, mcPairVal M θ Q P = mcPairVal M θ P Q) ↔ Lift.Covariance M θ := by
  constructor
  · intro p
    have h : mcPairVal (project M θ) θ = mcPairVal M θ := by
      funext P Q
      rw [native_projection A,p]
      ring
    have hp : Reconstruction.MatrixPositive (mcPairVal (project M θ) θ) := positive A
    rw [h] at hp
    exact (native_iff A).mp hp
  exact fun c P Q => (mcPairVal_symm_of_perm_theta A.hmc_os.1 A.hPerm_mix c A.hReal_mix P Q).1

theorem extension_iff :
    Lift.Covariance M θ ↔
      ∃! X : Distributions (rank A), @Eq (CompactOS.Data (rank A))
        (CompactOS.restrict X) (arrays A) ∧ Basic X ∧ OriginalGrowth X :=
  Iff.trans ⟨strong A,fun h => (full_iff A).mp h.positive⟩ CompactOS.extension_iff

end AllSectors

#print axioms AllSectors.unchanged
#print axioms AllSectors.data_eq
#print axioms AllSectors.arrays_eq
#print axioms AllSectors.word_project
#print axioms AllSectors.full_iff

#print axioms AllSectors.native_iff
#print axioms AllSectors.symmetric_iff
#print axioms AllSectors.extension_iff

end AperantonAudit
