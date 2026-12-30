module

public import AllSpace

@[expose] public section

/-!
# Unitary equivalence on the entire space before imposing time covariance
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

variable {X : Distributions (rank A)} {B : Kernels (rank A)}
  (d : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (hermitianPart (arrays A)))

include r in
theorem fixed_part : @Eq (CompactOS.Data (rank A)) (arrays A) (hermitianPart (arrays A)) :=
  (part_eq_of_self_dual (strong A r).self_dual).symm

include d

theorem dynamics (h : Basic X) :
    ∃! U : (E2.Space h.positive) →ₗᵢ[ℂ] space A,
      (∀ a : CompactOS.Chain (rank A), U (E2.vector h.positive a.packet) = states A a) ∧
      LinearMap.range U.toLinearMap = ⊤ ∧
      U (E2.omega h.positive) = unitVector A ∧
      ∀ t : ℝ, 0 ≤ t → ∀ z, U (E2.heat h.positive h.invariance.translation t z) =
        evolution A t (U z) := by
  let e : E2 X := h.positive
  obtain ⟨U,hU,hu⟩ := CompactOS.embedding e (states A)
    (by rw [d]; exact inner_states A)
  refine ⟨U,⟨hU,(embedding_range e U _ hU).trans (total A),?_,?_⟩,fun V hv => hu V hv.1⟩
  · change U (E2.vector e (emptyPacket (rank A))) = _
    rw [← empty_packet,hU,vacuum]
  intro t ht
  apply E2.heat_intertwines e h.invariance.translation (U := U) (T := evolution A t) ht
  apply shift_identity e U.toContinuousLinearMap
    ((evolution A t).comp U.toContinuousLinearMap) ht
  intro a
  change U _ = evolution A t (U _)
  rw [hU,hU,shift]

theorem unitary (h : Basic X) :
    ∃! U : (E2.Space h.positive) ≃ₗᵢ[ℂ] space A,
      (∀ a : CompactOS.Chain (rank A), U (E2.vector h.positive a.packet) = states A a) ∧
      U (E2.omega h.positive) = unitVector A ∧
      ∀ t : ℝ, 0 ≤ t → ∀ z, U (E2.heat h.positive h.invariance.translation t z) =
        evolution A t (U z) := by
  obtain ⟨U,⟨u,w,o,g⟩,unique⟩ := dynamics A d h
  refine ⟨LinearIsometryEquiv.ofSurjective U (LinearMap.range_eq_top.mp w),⟨u,o,g⟩,?_⟩
  rintro V ⟨hv,ho,hg⟩
  have he := unique V.toLinearIsometry ⟨hv,LinearMap.range_eq_top.mpr V.surjective,ho,hg⟩
  exact LinearIsometryEquiv.ext fun x => congrArg (fun S => S x) he

theorem cluster (b : FullBoundary X B) (h : Basic X) {s : ℝ} (hs : 0 < s) :
    E2.SimpleOn ⊤ (unitVector A) (evolution A s) ↔ ComponentData.Clustering B := by
  obtain ⟨U,⟨_,w,ho,g⟩,_⟩ := dynamics A d h
  let et : E1a X := h.invariance.translation
  exact (E2.simpleOn_iff h.positive et w ho (g s hs.le) hs).trans
    ((E2.fixed_cluster h.positive et h.normalized h.invariance h.symmetry).trans (b.cluster_iff h))

theorem grid (h : Basic X) {s : ℝ} (hs : 0 < s) (μ : ℝ) :
    E2.BoundOn ⊤ (unitVector A) (evolution A (s/2)) (Real.exp (-(s*μ))) ↔
      GridGap X s μ := by
  obtain ⟨U,⟨_,w,ho,g⟩,_⟩ := dynamics A d h
  let et : E1a X := h.invariance.translation
  exact (E2.boundOn_iff h.positive et w ho (g _ (half_pos hs).le) hs h.normalized).trans
    (E2.packet_step_iff h.positive et h.normalized hs)

theorem gap (b : FullBoundary X B) (w : ComponentData.WightmanAxioms B)
    {s : ℝ} (hs : 0 < s) (μ : ℝ) :
    E2.BoundOn ⊤ (unitVector A) (evolution A (s/2)) (Real.exp (-(s*μ))) ↔ EnergyGap w μ :=
  (grid A d (b.axioms w).1.basic hs μ).trans (b.gap w hs μ).symm

end AllSectors

#print axioms AllSectors.fixed_part
#print axioms AllSectors.dynamics
#print axioms AllSectors.unitary
#print axioms AllSectors.cluster
#print axioms AllSectors.grid
#print axioms AllSectors.gap

end AperantonAudit
