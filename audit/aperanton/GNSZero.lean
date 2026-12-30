module

public import GNSRaw

@[expose] public section

/-!
# The orthogonal complement of the native boundary packets kills the vector tube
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

def tubeState (a : Fin (m+1) → FullChannelIdx4D) (z : ComplexPoints (m+1)) :=
  nativeTube A r m a (increments z)

theorem tube_hol (a : Fin (m+1) → FullChannelIdx4D) :
    DifferentiableOn ℂ (tubeState A r a) (domain univ) := by
  have hd : Differentiable ℂ (@increments m) := by
    apply differentiable_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simp only [increments,Fin.cases_zero];fun_prop
    | succ j =>
      simp only [increments,Fin.cases_succ]
      unfold differences
      fun_prop
  exact (raw_hol A r a).comp hd.differentiableOn (fun z hz => (in_tube z).mpr hz)

theorem smear (a : Fin (m+1) → FullChannelIdx4D) (f : Test (m+1))
    (hf : HasCompactSupport ⇑f) (v : space A) {s : ℝ} (hs : 0 < s) :
    ⟪v,mcGenStateTubePairing m (nativeTube A r m a) timeAxisEta s f⟫_ℂ =
      ∫ x, ⟪v,tubeState A r a (Forward.point x (s • ramp timeAxisEta (m+1)))⟫_ℂ * f x := by
  let y := s • ramp timeAxisEta (m+1)
  have hy : y ∈ Forward.Directions univ :=
    Forward.directions_smul (ramp_mem timeAxisEta_mem_forwardCone4D) hs
  let F := fun x => tubeState A r a (Forward.point x y)
  have hc : Continuous F := (tube_hol A r a).continuousOn.comp_continuous
    ((Forward.point_continuous _).comp (continuous_id.prodMk continuous_const))
    fun x => Forward.point_mem x hy
  have hi := (f.continuous.smul hc).integrable_of_hasCompactSupport
    (μ := volume) (hf.smul_right (f' := F))
  have he : mcGenStateTubePairing m (nativeTube A r m a) timeAxisEta s f = ∫ x, f x • F x := by
    simp only [mcGenStateTubePairing,F,y,tubeState,same_ramp]
  rw [he]
  refine ((innerSL ℂ v).integral_comp_comm hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change ⟪v,f x • F x⟫_ℂ = ⟪v,F x⟫_ℂ * f x
  rw [inner_smul_right,mul_comm]

theorem tube_zero (a : Fin (m+1) → FullChannelIdx4D) (v : space A)
    (hv : ∀ f, ⟪v,nativeState A r (m+1) a f⟫_ℂ = 0)
    {x : Events (m+1)} (hx : x ∈ positiveTimes (m+1)) :
    ⟪v,nativeTube A r m a (stateWickDiff m x)⟫_ℂ = 0 := by
  let F := fun z => ⟪v,tubeState A r a z⟫_ℂ
  have he : Forward.ZeroTrace F (ramp timeAxisEta (m+1)) := by
    intro f hf
    have ht := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (raw_limit A r a f)
    rw [hv] at ht
    exact ht.congr' (eventually_nhdsWithin_of_forall fun _ h => smear A r a f hf v h)
  have hd : DifferentiableOn ℂ F (domain univ) :=
    (innerSL ℂ v).differentiable.comp_differentiableOn (tube_hol A r a)
  rw [← wick_increments]
  exact he.unique hd (ramp_mem timeAxisEta_mem_forwardCone4D) (wick_domain hx)

end AllSectors.GNS

#print axioms AllSectors.GNS.tube_hol
#print axioms AllSectors.GNS.smear
#print axioms AllSectors.GNS.tube_zero

end AperantonAudit
