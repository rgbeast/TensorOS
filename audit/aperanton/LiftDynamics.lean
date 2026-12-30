module

public import LiftProjection
public import NamedDynamics

@[expose] public section

/-!
# The bare semigroup acts on the reconstructed Hermitian part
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

include A

theorem weak_data : CompactOS.Weak (namedInput M) := by
  rw [← spread_extract]
  exact Bare.weak ⟨S,M,θ,⟨A⟩,rfl⟩

lemma native_real (a b : CompactOS.Chain namedRank) :
    ((mcPairVal M θ (toChain select a) (toChain select b)).re : ℂ) =
      mcPairVal M θ (toChain select a) (toChain select b) :=
  Complex.ext rfl (mcPairVal_im_eq_zero_of_real A.hReal_mix _ _).symm

lemma vector_inner_part (a b : CompactOS.Chain namedRank) :
    ⟪namedVector A a,namedVector A b⟫_ℂ = gram (hermitianPart (namedInput M)) a b := by
  have hv : ⟪vector A select a,vector A select b⟫_ℂ =
      ((mcKern M θ (toChain select a) (toChain select b) : ℝ) : ℂ) := by
    rw [vector,vector,Cx.inner_ofReal,osEmbed_inner]
    change ((mcForm M θ (Finsupp.single (toChain select a) 1)
      (Finsupp.single (toChain select b) 1) : ℝ) : ℂ) = _
    rw [mcForm_single,one_mul,one_mul]
  rw [namedVector,namedVector,inner_smul_left,inner_smul_right,amp_real,hv,mcKern,
    gram_part (weak_data A).invariance,scaled_pair A,scaled_pair A,map_mul,map_mul,
    amp_real,amp_real]
  have he := native_real A b a
  have hc := congrArg (conj : ℂ → ℂ) he
  rw [Complex.conj_ofReal,he] at hc
  rw [← hc,Complex.ofReal_div,Complex.ofReal_add,native_real A,native_real A,
    Complex.ofReal_ofNat]
  ring

variable {X : Distributions namedRank} {B : Kernels namedRank}
  (d : @Eq (CompactOS.Data namedRank) (CompactOS.restrict X) (hermitianPart (namedInput M)))

include d in
theorem bare_dynamics (h : Basic X) :
    ∃! U : (E2.Space h.positive) →ₗᵢ[ℂ] OSHilbertC (mcOSData A.hmc_os),
      (∀ a : CompactOS.Chain namedRank, U (E2.vector h.positive a.packet) = namedVector A a) ∧
      LinearMap.range U.toLinearMap = sectorSpace A ∧
      U (E2.omega h.positive) = unitVector A ∧
      ∀ s : ℝ, 0 ≤ s → ∀ v, U (E2.heat h.positive h.invariance.translation s v) =
        evolution A s (U v) := by
  obtain ⟨U,⟨u,w,ho,g⟩,unique⟩ := native_extension A h.positive
    (by rw [d]; exact vector_inner_part A)
  refine ⟨U,⟨u,w,ho,fun t ht => E2.heat_intertwines h.positive h.invariance.translation
    (U := U) (T := evolution A t) ht (g t ht)⟩,?_⟩
  rintro V ⟨e,f,o,v⟩
  refine unique V ⟨e,f,o,?_⟩
  intro t ht a
  rw [← E2.heat_vector h.positive h.invariance.translation a ht]
  exact v t ht _

theorem bare_invariant {s : ℝ} (hs : 0 ≤ s) :
    ∀ v ∈ sectorSpace A, evolution A s v ∈ sectorSpace A := by
  obtain ⟨_,⟨e,h,_⟩,_⟩ := CompactOS.extension_iff.mp (weak_data A).part
  obtain ⟨U,⟨_,w,_,g⟩,_⟩ := bare_dynamics A e h
  rw [← w]
  rintro _ ⟨v,rfl⟩
  exact ⟨_,g s hs v⟩

include d in
theorem bare_grid (h : Basic X) {s : ℝ} (hs : 0 < s) (μ : ℝ) :
    E2.BoundOn (sectorSpace A) (unitVector A) (evolution A (s/2)) (Real.exp (-(s*μ))) ↔
      GridGap X s μ := by
  obtain ⟨U,⟨_,w,ho,g⟩,_⟩ := bare_dynamics A d h
  let et : E1a X := h.invariance.translation
  exact (E2.boundOn_iff h.positive et w ho (g _ (half_pos hs).le) hs h.normalized).trans
    (E2.packet_step_iff h.positive et h.normalized hs)

include d in
theorem bare_cluster (b : FullBoundary X B) (h : Basic X) {s : ℝ} (hs : 0 < s) :
    E2.SimpleOn (sectorSpace A) (unitVector A) (evolution A s) ↔ ComponentData.Clustering B := by
  obtain ⟨U,⟨_,w,ho,g⟩,_⟩ := bare_dynamics A d h
  let et : E1a X := h.invariance.translation
  exact (E2.simpleOn_iff h.positive et w ho (g s hs.le) hs).trans
    ((E2.fixed_cluster h.positive et h.normalized h.invariance h.symmetry).trans (b.cluster_iff h))

end Lift

#print axioms Lift.weak_data
#print axioms Lift.vector_inner_part
#print axioms Lift.bare_dynamics
#print axioms Lift.bare_invariant
#print axioms Lift.bare_grid
#print axioms Lift.bare_cluster

end AperantonAudit
