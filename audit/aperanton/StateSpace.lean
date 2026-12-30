module

public import Transfer

@[expose] public section

/-!
# The same vacuum and Euclidean time evolution

The common closed subspace is specified explicitly. We make no
generation assumption about the channels outside the three sectors.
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

open Aperanton.ClaySpecFieldAlgebra4D (shiftFn shiftFn_apply)

lemma empty_chain (σ : Index ρ → FullChannelIdx4D) :
    toChain σ (CompactOS.empty ρ) = mcVac FullChannelIdx4D := by
  have h : σ ∘ (Fin.elim0 : Fin 0 → Index ρ) = Fin.elim0 := funext fun k => Fin.elim0 k
  unfold toChain CompactOS.empty
  dsimp only
  rw [h]

theorem vector_empty (σ : Index ρ → FullChannelIdx4D) :
    vector A σ (CompactOS.empty ρ) = osVacuumC (mcOSData A.hmc_os) := by
  rw [vector,empty_chain]
  rfl

lemma shift_chain (σ : Index ρ → FullChannelIdx4D) (a : CompactOS.Chain ρ)
    {s : ℝ} (hs : 0 ≤ s) :
    toChain σ (a.later hs) = mcShift s hs (toChain σ a) := by
  apply MCPChain_eq_of_parts
  funext j
  apply SchwartzMap.ext
  intro v
  rw [shiftFn_apply]
  rfl

theorem vector_later (σ : Index ρ → FullChannelIdx4D) (a : CompactOS.Chain ρ)
    {s : ℝ} (hs : 0 ≤ s) :
    vector A σ (a.later hs) = osSemigroupC (mcOSData A.hmc_os) s (vector A σ a) := by
  rw [vector,vector,shift_chain,osSemigroupC,Cx.map_ofReal,osSemigroup_embed _ hs]
  congr 2
  change _ = Finsupp.mapDomain (mcShiftT s) (Finsupp.single (toChain σ a) 1)
  rw [Finsupp.mapDomain_single,mcShiftT_of_nonneg hs]

variable {X : Distributions ρ}

include r in
theorem isometry (h : CorrectParity θ σ) (d : Agrees M σ X) (e : E2 X) :
    ∃! U : e.Space →ₗᵢ[ℂ] OSHilbertC (mcOSData A.hmc_os),
      (∀ a : CompactOS.Chain ρ, U (e.vector a.packet) = vector A σ a) ∧
      LinearMap.range U.toLinearMap =
        (Submodule.span ℂ (range (vector A σ))).topologicalClosure ∧
      U e.omega = osVacuumC (mcOSData A.hmc_os) ∧
      ∀ (s : ℝ) (hs : 0 ≤ s) (a : Packet ρ),
        U (e.vector (a.later s hs)) = osSemigroupC (mcOSData A.hmc_os) s (U (e.vector a)) := by
  have hx := restrict_iff.mpr d
  obtain ⟨U,hU,hu⟩ := CompactOS.embedding e (vector A σ)
    (by rw [hx]; exact vector_inner A r h)
  refine ⟨U,⟨hU,embedding_range e U _ hU,?_,?_⟩,fun V hv => hu V hv.1⟩
  · rw [E2.omega,← empty_packet,hU,vector_empty]
  intro s hs
  apply shift_identity e U.toContinuousLinearMap
    ((osSemigroupC (mcOSData A.hmc_os) s).comp U.toContinuousLinearMap) hs
  intro a
  change U _ = osSemigroupC _ s (U _)
  rw [hU,hU,vector_later]

include r in
theorem state_space :
    ∃ (X : Distributions rank) (h : Basic X),
      Agrees M channel X ∧ FullBoundary X (projected A r channel) ∧
      ∃! U : E2.Space h.positive →ₗᵢ[ℂ] OSHilbertC (mcOSData A.hmc_os),
        (∀ a : CompactOS.Chain rank, U (E2.vector h.positive a.packet) = vector A channel a) ∧
        LinearMap.range U.toLinearMap =
          (Submodule.span ℂ (range (vector A channel))).topologicalClosure ∧
        U (E2.omega h.positive) = osVacuumC (mcOSData A.hmc_os) ∧
        ∀ (s : ℝ) (hs : 0 ≤ s) (a : Packet rank),
          U (E2.vector h.positive (a.later s hs)) =
            osSemigroupC (mcOSData A.hmc_os) s (U (E2.vector h.positive a)) := by
  obtain ⟨Y,⟨d,h,_,b,_⟩,_⟩ := reconstruction A r
  exact ⟨Y,h,d,b,isometry A r (channel_parity A) d h.positive⟩

#print axioms vector_empty
#print axioms vector_later
#print axioms isometry
#print axioms state_space

end AperantonAudit
