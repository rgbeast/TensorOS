module

public import GNSDynamics

@[expose] public section

/-!
# The tube for vector states includes the first time increment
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

def increments (z : ComplexPoints (m+1)) : ComplexPoints (m+1) :=
  Fin.cases (z 0) (differences z)

theorem in_tube (z : ComplexPoints (m+1)) :
    increments z ∈ ForwardTubeSet (m+1) ↔ z ∈ domain univ := by
  change (∀ j, imVec4 (increments z j) ∈ ForwardCone4D) ↔
    Forward.imagPart z ∈ Forward.Directions univ
  have he (i : Fin (m+1)) : imVec4 (increments z i) = Forward.step (Forward.imagPart z) i := by
    cases i using Fin.cases with
    | zero => simp [Forward.step,increments];rfl
    | succ j =>
      rw [step_succ,increments,Fin.cases_succ]
      funext μ
      exact Complex.sub_im _ _
  simp only [Forward.directions_iff,mem_univ,true_implies,same_cone,he,Timelike]

def ramp (η : Spacetime4) (n : ℕ) : Events n := fun j μ => (j.val+1:ℕ) * η μ

theorem ramp_mem {η : Spacetime4} (h : η ∈ ForwardCone4D) :
    ramp η (m+1) ∈ Forward.Directions univ := by
  rw [Forward.directions_iff]
  intro j _
  have e : Forward.step (ramp η (m+1)) j = η := by
    cases j using Fin.cases with
    | zero => ext μ; simp [Forward.step,ramp]
    | succ i => rw [step_succ];funext μ;simp [ramp,add_mul]
  rw [e]
  exact (same_cone _).mp h

lemma same_ramp (η : Spacetime4) (s : ℝ) (x : Events (m+1)) :
    increments (Forward.point x (s • ramp η (m+1))) = stateTubeDiff m η s x := by
  funext i μ
  cases i using Fin.cases with
  | zero => simp [increments,Forward.point,stateTubeDiff,ramp]
            exact mul_comm _ _
  | succ j =>
    simp [increments,differences,Forward.point,ramp,stateTubeDiff,minkowskiTubeDiff]
    ring

lemma wick_increments (x : Events (m+1)) :
    increments (wick x) = stateWickDiff m x := by
  funext j μ
  cases j using Fin.cases with
  | zero => by_cases h : μ = 0 <;> simp [increments,stateWickDiff,wick,multiplier,h]
  | succ i => rw [increments,Fin.cases_succ,same_wick,stateWickDiff,Fin.cases_succ]

lemma wick_domain {x : Events (m+1)} (h : x ∈ positiveTimes (m+1)) :
    wick x ∈ domain univ := by
  intro i _
  cases i using Fin.cases with
  | zero =>
    rw [Forward.margin_iff]
    have e : Forward.step (Forward.imagPart (wick x)) 0 = TensorOS.time (x 0 0) := by
      funext μ
      by_cases k : μ = 0 <;> simp [wick,multiplier,Forward.step,Forward.imagPart,TensorOS.time,k]
    rw [e]
    refine ⟨h.2 0,?_⟩
    simpa [square,spaceSq,TensorOS.time] using! neg_neg_of_pos (sq_pos_of_pos (h.2 0))
  | succ i => exact wick_mem.mpr h.1 _ (by simp [afterFirst])

end AllSectors.GNS

#print axioms AllSectors.GNS.in_tube
#print axioms AllSectors.GNS.ramp_mem
#print axioms AllSectors.GNS.same_ramp
#print axioms AllSectors.GNS.wick_increments
#print axioms AllSectors.GNS.wick_domain

end AperantonAudit
