module

public import GNSTests

@[expose] public section

/-!
# Cartesian point vectors in the native Hilbert space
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

variable (h : Basic X) {U : E2.Space h.positive ≃ₗᵢ[ℂ] space A}
  (hu : ∀ p : CompactOS.Chain (rank A), U (E2.vector h.positive p.packet) = states A p)

include hu in
theorem strong_limit (b : FullBoundary X B) {x : Events n} (hx : x ∈ positiveTimes n)
    {N : ℕ} {p : ℕ → Slab n} (hp : ∀ k, (p k).test = probeAt x (k+N))
    (i : Fin n → Index (rank A)) :
    Tendsto (fun k => states A ⟨n,i,p k⟩) atTop
      (𝓝 (U (E2.state h.positive ⟨n,i,x,hx⟩))) := by
  have ht : Tendsto (fun k => k + N) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k N) tendsto_id
  have hc : Concentrates atTop (fun k => (p k).test) x := by
    simp only [hp]
    exact (probe_limit x).comp ht
  let a : TensorOS.Word (rank A) := ⟨n,i,x,hx⟩
  let q : a.Approximation := ⟨fun k => (p k).test,fun k => (p k).support,hc⟩
  obtain ⟨F,g,hf⟩ := b.ordered
  have he := E2.state_limit h.positive (g.density (represented_holomorphic hf)) q
  apply ((U.continuous.tendsto _).comp he).congr'
  exact Eventually.of_forall fun k => hu ⟨n,i,p k⟩

def untwist (x : Events (m+1)) (a : Fin (m+1) → FullChannelIdx4D) : space A :=
  (weight θ a)⁻¹ • nativeTube A r m a (stateWickDiff m x)

theorem weak_untwist {x : Events (m+1)} (hx : x ∈ positiveTimes (m+1))
    {N : ℕ} {p : ℕ → Slab (m+1)} (hp : ∀ k, (p k).test = probeAt x (k+N))
    (Q : MCPChain FullChannelIdx4D) (a : Fin (m+1) → FullChannelIdx4D) :
    Tendsto (fun k => ⟪mcWickVec A.hmc_os (phase θ) Q,wordState A (p k) a⟫_ℂ)
      atTop (𝓝 ⟪mcWickVec A.hmc_os (phase θ) Q,untwist A r x a⟫_ℂ) := by
  have hl := (weak_limit A r hx hp Q a).const_mul (weight θ a)⁻¹
  simpa only [untwist,inner_smul_right,inv_mul_cancel_left₀ (weight_ne θ a)] using! hl

def atPoint (x : Events (m+1)) (i : Fin (m+1) → Index (rank A)) : space A :=
  (family A).combine (fun u => untwist A r x (A.basisChan ∘ u)) i

theorem weak_cartesian {x : Events (m+1)} (hx : x ∈ positiveTimes (m+1))
    {N : ℕ} {p : ℕ → Slab (m+1)} (hp : ∀ k, (p k).test = probeAt x (k+N))
    (Q : MCPChain FullChannelIdx4D) (i : Fin (m+1) → Index (rank A)) :
    Tendsto (fun k => ⟪mcWickVec A.hmc_os (phase θ) Q,states A ⟨m+1,i,p k⟩⟫_ℂ)
      atTop (𝓝 ⟪mcWickVec A.hmc_os (phase θ) Q,atPoint A r x i⟫_ℂ) := by
  simp only [states,Cartesian.Family.vectors,Cartesian.Family.combine,atPoint,
    inner_sum,inner_smul_right]
  exact tendsto_finsetSum _ fun t _ =>
    (weak_untwist A r hx hp Q (A.basisChan ∘ (family A).word i t)).const_mul _

include hu in
theorem point (b : FullBoundary X B) {x : Events (m+1)} (hx : x ∈ positiveTimes (m+1))
    (i : Fin (m+1) → Index (rank A)) :
    U (E2.state h.positive ⟨m+1,i,x,hx⟩) = atPoint A r x i := by
  obtain ⟨N,p,hp⟩ := slabs hx
  refine eq_of_forall_inner_mcWickVec A.hmc_os (phase θ) (phase_norm θ) fun Q => ?_
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := mcWickVec A.hmc_os (phase θ) Q)).inner
    (𝕜 := ℂ) (strong_limit A h hu b hx hp i)) (weak_cartesian A r hx hp Q i)

theorem state_empty (b : FullBoundary X B) (i : Fin 0 → Index (rank A))
    (x : Events 0) (hx : x ∈ positiveTimes 0) :
    E2.state h.positive ⟨0,i,x,hx⟩ = E2.omega h.positive := by
  have hi : i = Fin.elim0 := Subsingleton.elim _ _
  have he : x = 0 := Subsingleton.elim _ _
  subst i x
  obtain ⟨_,g,hg⟩ := b.ordered
  symm
  change E2.vector h.positive (emptyPacket (rank A)) = _
  rw [E2.integral_representation h.positive (g.density (represented_holomorphic hg))
    (a := emptyPacket (rank A)) (HasCompactSupport.of_compactSpace ⇑unitTest)]
  change (∫ x : Events 0, (1:ℂ) • E2.point h.positive Fin.elim0 x) = _
  rw [Measure.volume_pi_eq_dirac (x := (0 : Events 0)),integral_dirac,one_smul,
    E2.point_eq h.positive _ hx]

end AllSectors.GNS

#print axioms AllSectors.GNS.strong_limit
#print axioms AllSectors.GNS.weak_untwist
#print axioms AllSectors.GNS.weak_cartesian
#print axioms AllSectors.GNS.point
#print axioms AllSectors.GNS.state_empty

end AperantonAudit
