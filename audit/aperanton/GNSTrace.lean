module

public import GNSFunctional

@[expose] public section

/-!
# Transport of compact-test boundary limits through the Cartesian coefficient sum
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

open TensorWightman.Tube TensorWightman.Profile
open TensorWightman.QFT.JointVacuum (relative Functional product toPosition)
open TensorWightman.QFT.TensorLabels (component)
open TensorWightman.QFT.Wightman.Multiplet renaming phase → wickPhase
open Fields (basis)
open OperatorTheory (reconstruct)
variable (w : WightmanAxioms B)


open Forward (WeakTrace Directions)

lemma trace_scale {F : ComplexPoints n → ℂ} {y : Events n} {u : Test n → ℂ}
    (h : WeakTrace F y u) (c : ℂ) :
    WeakTrace (fun z => c * F z) y (fun f => c * u f) := by
  intro f hf
  apply ((h f hf).const_mul c).congr'
  filter_upwards with s
  simp only [mul_assoc,integral_const_mul]

lemma trace_sum {I : Type} [Fintype I] (F : I → ComplexPoints n → ℂ) (y : Events n)
    (hy : y ∈ Directions univ) (u : I → Test n → ℂ)
    (hc : ∀ i, DifferentiableOn ℂ (F i) (domain univ))
    (h : ∀ i, WeakTrace (F i) y (u i)) :
    WeakTrace (fun z => ∑ i, F i z) y (fun f => ∑ i, u i f) := by
  intro f hf
  apply (tendsto_finsetSum Finset.univ fun i _ => h i f hf).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hi (i : I) (_ : i ∈ Finset.univ) :=
    ((Forward.slice_continuous (hc i).continuousOn (Forward.directions_smul hy hs)).mul
      f.continuous).integrable_of_hasCompactSupport (μ := volume)
      (hf.mul_left (f := fun x => F i (Forward.point x (s • y))))
  simp only [Finset.sum_mul]
  exact (integral_finsetSum _ hi).symm

theorem trace_raw (u : space A) (a : Fin (m+1) → FullChannelIdx4D) :
    WeakTrace (fun z => ⟪u,tubeState A r a z⟫_ℂ) (ramp timeAxisEta (m+1))
      (fun f => ⟪u,nativeState A r (m+1) a f⟫_ℂ) := by
  intro f hf
  have ht := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (raw_limit A r a f)
  exact ht.congr' (eventually_nhdsWithin_of_forall fun _ h => smear A r a f hf u h)

def jointTube (i : Fin (m+1) → Index (rank A)) (z : ComplexPoints (m+1)) :=
  (family A).combine (fun t => (weight θ (A.basisChan ∘ t))⁻¹ •
    tubeState A r (A.basisChan ∘ t) z) i

theorem joint_hol (i : Fin (m+1) → Index (rank A)) (u : space A) :
    DifferentiableOn ℂ (fun z => ⟪u,jointTube A r i z⟫_ℂ) (domain univ) := by
  apply (innerSL ℂ u).differentiable.comp_differentiableOn
  unfold jointTube Family.combine
  refine DifferentiableOn.fun_sum fun t _ => ?_
  let a := A.basisChan ∘ (family A).word i t
  exact ((tube_hol A r a).const_smul ((weight θ a)⁻¹)).const_smul ((family A).coeff i t)

theorem joint_trace (i : Fin (m+1) → Index (rank A)) (u : space A) :
    WeakTrace (fun z => ⟪u,jointTube A r i z⟫_ℂ) (ramp timeAxisEta (m+1))
      (fun f => ⟪u,unitary A r (packed A r i (transport _ f))⟫_ℂ) := by
  let c (t : (family A).Terms i) := A.basisChan ∘ (family A).word i t
  let d t := (family A).coeff i t
  let F t z := d t * ((weight θ (c t))⁻¹ * ⟪u,tubeState A r (c t) z⟫_ℂ)
  let f t g := d t * ((weight θ (c t))⁻¹ * ⟪u,nativeState A r (m+1) (c t) g⟫_ℂ)
  have he : ∀ t, DifferentiableOn ℂ (F t) (domain univ) := fun t =>
    (((innerSL ℂ u).differentiable.comp_differentiableOn
      (tube_hol A r (c t))).const_mul _).const_mul _
  have ht := trace_sum F _ (ramp_mem timeAxisEta_mem_forwardCone4D) f he (fun t =>
    trace_scale (trace_scale (trace_raw A r u (c t)) _) _)
  simpa only [jointTube,packed,Cartesian.Family.combine,map_sum,inner_sum,map_smul,
    inner_smul_right,nativeKet,ContinuousLinearEquiv.symm_apply_apply,on_state] using! ht

theorem joint_wick (x : Events (m+1)) (i : Fin (m+1) → Index (rank A)) :
    jointTube A r i (wick x) = atPoint A r x i := by
  simp only [jointTube,atPoint,untwist,tubeState,wick_increments]

end AllSectors.GNS

#print axioms AllSectors.GNS.trace_scale
#print axioms AllSectors.GNS.trace_sum
#print axioms AllSectors.GNS.trace_raw
#print axioms AllSectors.GNS.joint_hol
#print axioms AllSectors.GNS.joint_trace
#print axioms AllSectors.GNS.joint_wick

end AperantonAudit
