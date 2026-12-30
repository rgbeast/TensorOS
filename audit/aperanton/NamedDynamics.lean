module

public import NamedSpace

@[expose] public section

/-!
# Semigroup, cluster property and gap on the named sector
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

variable {X : Distributions namedRank} {B : Kernels namedRank}
  {s μ : ℝ} (d : @Eq (CompactOS.Data namedRank) (CompactOS.restrict X) (namedInput M))

abbrev evolution := osSemigroupC (mcOSData A.hmc_os)
abbrev unitVector := osVacuumC (mcOSData A.hmc_os)

include r d in
theorem dynamics (h : Basic X) :
    ∃ U : (E2.Space h.positive) →ₗᵢ[ℂ] OSHilbertC (mcOSData A.hmc_os),
      (∀ a : CompactOS.Chain namedRank, U (E2.vector h.positive a.packet) = namedVector A a) ∧
      LinearMap.range U.toLinearMap = sectorSpace A ∧
      U (E2.omega h.positive) = unitVector A ∧
      ∀ (s : ℝ), 0 ≤ s → ∀ v, U (E2.heat h.positive h.invariance.translation s v) =
        evolution A s (U v) := by
  obtain ⟨U,⟨u,w,ho,g⟩,_⟩ := named_isometry A r d h.positive
  exact ⟨U,u,w,ho,fun t ht => E2.heat_intertwines h.positive h.invariance.translation
    (U := U) (T := evolution A t) ht (g t ht)⟩

include r in
theorem invariant (hs : 0 ≤ s) : ∀ v ∈ sectorSpace A, evolution A s v ∈ sectorSpace A := by
  obtain ⟨_,⟨e,h,_⟩,_⟩ := CompactOS.extension_iff.mp (named_axioms A r)
  obtain ⟨U,_,w,_,g⟩ := dynamics A r e h
  rw [← w]
  rintro _ ⟨v,rfl⟩
  exact ⟨_,g s hs v⟩

include r d in
theorem sector_cluster (b : FullBoundary X B) (h : Basic X) (hs : 0 < s) :
    E2.SimpleOn (sectorSpace A) (unitVector A) (evolution A s) ↔ ComponentData.Clustering B := by
  obtain ⟨U,_,w,ho,g⟩ := dynamics A r d h
  let et : E1a X := h.invariance.translation
  exact (E2.simpleOn_iff h.positive et w ho (g s hs.le) hs).trans
    ((E2.fixed_cluster h.positive et h.normalized h.invariance h.symmetry).trans (b.cluster_iff h))

include r d in
theorem sector_grid (h : Basic X) (hs : 0 < s) (μ : ℝ) :
    E2.BoundOn (sectorSpace A) (unitVector A) (evolution A (s/2)) (Real.exp (-(s*μ))) ↔
      GridGap X s μ := by
  obtain ⟨U,_,w,ho,g⟩ := dynamics A r d h
  let et : E1a X := h.invariance.translation
  exact (E2.boundOn_iff h.positive et w ho (g _ (half_pos hs).le) hs h.normalized).trans
    (E2.packet_step_iff h.positive et h.normalized hs)

include r d in
theorem sector_gap (b : FullBoundary X B) (w : ComponentData.WightmanAxioms B)
    (hs : 0 < s) (μ : ℝ) :
    E2.BoundOn (sectorSpace A) (unitVector A) (evolution A (s/2)) (Real.exp (-(s*μ))) ↔
      EnergyGap w μ :=
  (sector_grid A r d (b.axioms w).1.basic hs μ).trans (b.gap w hs μ).symm

include r in
theorem sector_reconstruction (hs : 0 < s) (hm : 0 < μ)
    (hg : E2.BoundOn (sectorSpace A) (unitVector A) (evolution A (s/2)) (Real.exp (-(s*μ)))) :
    ∃! X : Distributions namedRank,
      @Eq (CompactOS.Data namedRank) (CompactOS.restrict X) (namedInput M) ∧
      Euclidean X ∧ OriginalGrowth X ∧
      ∃! B : Kernels namedRank, FullBoundary X B ∧ OutputGrowth B ∧ SameValues A r X B ∧
        ∃ w : ComponentData.WightmanAxioms B, EnergyGap w μ := by
  obtain ⟨Y,⟨e,h,g,D,⟨b,k,t,_,_,v⟩,_⟩,_⟩ := named_reconstruction A r
  have eg := (sector_grid A r e h hs μ).mp hg
  have hy := h.gapped eg hs hm
  have c := (b.cluster_iff h).mp hy.cluster
  have w : ComponentData.WightmanAxioms D :=
    ⟨k.normalized,k.positivity,k.covariance,k.locality,k.spectrum,c⟩
  exact ⟨Y,⟨e,hy,g,D,⟨b,t,v,w,(b.gap w hs μ).mpr eg⟩,fun _ z => z.1.unique b⟩,
    fun _ z => restrict_injective (z.1.trans e.symm)⟩

#print axioms dynamics
#print axioms invariant
#print axioms sector_cluster
#print axioms sector_grid
#print axioms sector_gap
#print axioms sector_reconstruction

end AperantonAudit
