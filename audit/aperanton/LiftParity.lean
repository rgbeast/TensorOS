module

public import LiftActions

@[expose] public section

/-!
# Time reflection and the Wick phases of the lifted sector family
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
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
namespace Lift

open Aperanton.ContinuumO4Restoration4D

def reflect (i : Fin 4) : ℝ := if i = 0 then -1 else 1

def coef {𝕜 : Type} [One 𝕜] (p : 𝕜) : Named → 𝕜
  | none => p
  | some _ => 1

lemma parity (s : Named) (i : Slot s) :
    theta (basis ⟨s,i⟩) = coef (-1) s * ∏ k, reflect (dec s i k) := by
  rcases s with _|s
  · simp [order,coef]
    rfl
  cases s with
  | scalar =>
    simp [order,coef,rank]
    rfl
  | stress =>
    rw [show coef (-1 : ℝ) stress = 1 from rfl,one_mul]
    change _ = ∏ k : Fin 2, reflect (dec stress i k)
    rw [Fin.prod_univ_two]
    rfl
  | curvature =>
    change _ = (1 : ℝ) * ∏ k : Fin 4, reflect (dec curvature i k)
    rw [one_mul, Fin.prod_univ_four]
    rfl

lemma phase (s : Named) (i : Slot s) :
    fullWickPhase4D (canonicalWickPhaseInr theta) (basis ⟨s,i⟩) =
      coef (-Complex.I) s * ∏ k, indexWickFactor (dec s i k) := by
  rcases s with _|s
  · simp [order,coef]
    rfl
  rw [show coef (-Complex.I) (some s) = 1 from rfl,one_mul]
  refine Eq.trans ?_ (phase_power (θ := theta) s (dec (some s) i))
  cases s <;> rfl

lemma embedding (s : Named) (R : Rot) (j i : Slot s) :
    W s (embedSO4Real R) j i *
      fullWickPhase4D (canonicalWickPhaseInr theta) (basis ⟨s,j⟩) =
      fullWickPhase4D (canonicalWickPhaseInr theta) (basis ⟨s,i⟩) *
        (D s R j i : ℂ) := by
  rw [phase,phase,mul_left_comm, mul_assoc]
  apply congrArg (coef (-Complex.I) s * ·)
  change (∏ k, wickConjMat (embedSO4Real R) (dec s j k) (dec s i k)) * _ =
    _ * ((∏ k, R.val (dec s j k) (dec s i k) : ℝ) : ℂ)
  rw [Complex.ofReal_prod,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => wickConjMat_embedSO4Real_mul_wickFactor R _ _

lemma lift_parity (R U : Rot) (h : ∀ j i, reflect i * R.1 j i = reflect j * U.1 j i)
    (s : Named) (j i : Slot s) :
    theta (basis ⟨s,i⟩) * D s R j i = theta (basis ⟨s,j⟩) * D s U j i := by
  rw [parity,parity, mul_assoc,mul_assoc]
  apply congrArg (coef (-1) s * ·)
  change _ * (∏ k, R.val (dec s j k) (dec s i k)) =
    _ * (∏ k, U.val (dec s j k) (dec s i k))
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => h _ _

lemma planar (s : Named) (t : ℝ) (j i : Slot s) :
    theta (basis ⟨s,i⟩) * D s (mcRot01SO4 (-t)) j i =
      theta (basis ⟨s,j⟩) * D s (mcRot01SO4 t) j i := by
  apply lift_parity
  intro a b
  change reflect b * rot01Matrix (Real.cos (-t)) (Real.sin (-t)) a b =
    reflect a * rot01Matrix (Real.cos t) (Real.sin t) a b
  fin_cases a <;> fin_cases b <;> simp [reflect,rot01Matrix]

lemma spatial (s : Named) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (j i : Slot s) :
    theta (basis ⟨s,i⟩) * D s (so4BlockSO3 R) j i =
      theta (basis ⟨s,j⟩) * D s (so4BlockSO3 R) j i := by
  apply lift_parity
  intro a b
  change reflect b * blockSO3Mat R.val a b = reflect a * blockSO3Mat R.val a b
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp [reflect,blockSO3Mat]

end Lift

#print axioms Lift.embedding
#print axioms Lift.planar
#print axioms Lift.spatial

end AperantonAudit
