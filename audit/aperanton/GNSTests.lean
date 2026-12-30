module

public import GNSBumps

@[expose] public section

/-!
# The mixed pairing with a slab is the native off-diagonal pairing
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

abbrev chainOf (s : Slab n) (a : Fin n → FullChannelIdx4D) : MCPChain FullChannelIdx4D :=
  ⟨n,a,s.f,s.window.low,s.window.high,(common_radius s).choose,
    (common_radius s).choose_spec.1,s.real,(common_radius s).choose_spec.2,s.inside,
    s.window.positive,s.window.nonempty,s.window.separated⟩

lemma cross_identity (Q : MCPChain FullChannelIdx4D) (s : Slab n)
    (a : Fin n → FullChannelIdx4D) :
    schwartzStarRevProd Q.1 n (chainReflProd (mcToPChain Q)) s.test =
      (timeOrderedOSPairOffDiag (mcToPChain Q).toChain (mcToPChain (chainOf s a)).toChain).val := by
  apply SchwartzMap.ext
  intro x
  change schwartzStarRevProd (mcToPChain Q).r n (chainReflProd (mcToPChain Q)) s.test x = _
  rw [schwartzStarRevProd_apply,star_chainReflProd_leftRev,Slab.test,CompactOS.product_apply,
    pair_apply_block]
  rfl

def against (M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ : FullChannelIdx4D → ℝ) (Q : MCPChain FullChannelIdx4D)
    (a : Fin n → FullChannelIdx4D) (f : Test n) :=
  mcSvSingle (mcWickFunctional (S_mix := M) (phase θ) (Q.1+n)
    (Fin.append (fun i : Fin Q.1 => Q.2.1 (Fin.rev i)) a))
    (schwartzStarRevProd Q.1 n (chainReflProd (mcToPChain Q)) f)

include r in
theorem same_pairing (Q : MCPChain FullChannelIdx4D) (s : Slab n)
    (a : Fin n → FullChannelIdx4D) :
    ⟪mcWickVec A.hmc_os (phase θ) Q,weight θ a • wordState A s a⟫_ℂ =
      against M θ Q a s.test := by
  change ⟪_,mcWickVec A.hmc_os (phase θ) (chainOf s a)⟫_ℂ = _
  rw [inner_mcWickVec_eq_wickFunctional A.hmc_os A.hPerm_mix r A.hReal_mix
    (phase θ) (phase_dual A),against,cross_identity Q s a,mcSvSingle_val]
  rfl

theorem paired_limit {x : Events (m+1)} (hx : x ∈ positiveTimes (m+1))
    (Q : MCPChain FullChannelIdx4D) (a : Fin (m+1) → FullChannelIdx4D) :
    Tendsto (fun k => against M θ Q a (probeAt x k)) atTop
      (𝓝 ⟪mcWickVec A.hmc_os (phase θ) Q,nativeTube A r m a (stateWickDiff m x)⟫_ℂ) :=
  tendsto_inner_mcVn_stateWickDiff A.hmc_os A.hPerm_mix r A.hReal_mix (phase θ)
    (phase_norm θ) (phase_dual A) A.hC_chan_ge_one A.hShell_growth (mcSpaceOpC A.hmc_os)
    (mcSpaceOpC_laws A.hmc_os (phase θ)).1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.1
    (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.1 (mcSpaceOpC_laws A.hmc_os (phase θ)).2.2.2
    (mc_coneDecay A) m a x (hx.2 0)
    (fun j => sub_pos.mpr (hx.1 (show j.castSucc < j.succ from Fin.castSucc_lt_succ))) Q

theorem weak_limit {x : Events (m+1)} (hx : x ∈ positiveTimes (m+1))
    {N : ℕ} {p : ℕ → Slab (m+1)} (hp : ∀ k, (p k).test = probeAt x (k+N))
    (Q : MCPChain FullChannelIdx4D) (a : Fin (m+1) → FullChannelIdx4D) :
    Tendsto (fun k => ⟪mcWickVec A.hmc_os (phase θ) Q,weight θ a • wordState A (p k) a⟫_ℂ)
      atTop (𝓝 ⟪mcWickVec A.hmc_os (phase θ) Q,nativeTube A r m a (stateWickDiff m x)⟫_ℂ) := by
  have ht : Tendsto (fun k => k + N) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right k N)
    tendsto_id
  apply ((paired_limit A r hx Q a).comp ht).congr'
  filter_upwards with k
  rw [same_pairing A r,hp]
  rfl

end AllSectors.GNS

#print axioms AllSectors.GNS.cross_identity
#print axioms AllSectors.GNS.same_pairing
#print axioms AllSectors.GNS.paired_limit
#print axioms AllSectors.GNS.weak_limit

end AperantonAudit
