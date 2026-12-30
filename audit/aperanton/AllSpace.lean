module

public import AllPairing

@[expose] public section

/-!
# The lifted states fill the entire external Hilbert space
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

abbrev space := OSHilbertC (mcOSData A.hmc_os)
abbrev span := Submodule.span ℂ (Set.range (states A))

theorem basis_chain (p : PChain) (a : Fin n → (family A).Label) (h : p.r = n) :
    mcChainVec A.hmc_os (mcBasisChain A a p h) ∈ span A := by
  subst n
  let C := p.toChain
  let T : Slab p.r := ⟨⟨C.tLow,C.tHigh,C.hPos,C.hLowHigh,C.hOrder⟩,p.f,
    fun i => native_compact C.hR (C.hBdd i),C.hReal,C.hSlab⟩
  unfold span states
  rw [Cartesian.Family.span_vectors]
  exact Submodule.subset_span ⟨⟨p.r,a,T⟩,rfl⟩

theorem chain_mem (Q : MCPChain FullChannelIdx4D) :
    mcChainVec A.hmc_os Q ∈ span A := by
  rw [mcChainVec_full_basis_eq A Q]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (basis_chain A _ _ _)

theorem dense : Dense (span A : Set (space A)) := by
  apply (mcSumCurves A).dense.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  dsimp only
  unfold mcCurveV
  split
  · exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (chain_mem A _)
  exact Submodule.zero_mem _

theorem total : (span A).topologicalClosure = ⊤ := by
  apply top_unique
  exact fun z _ => dense A z

theorem vacuum : states A (CompactOS.empty (rank A)) = unitVector A := by
  let a := CompactOS.empty (rank A)
  let : Unique ((family A).Terms a.labels) := by
    unfold Cartesian.Family.Terms Choices a CompactOS.empty
    dsimp only
    infer_instance
  change (∑ u : (family A).Terms a.labels, (family A).coeff a.labels u •
    v A ((family A).onBasis a u)) = _
  rw [Fintype.sum_unique]
  have he : (family A).coeff a.labels default = 1 := by
    unfold Cartesian.Family.coeff amplitude a CompactOS.empty
    exact Finset.prod_of_isEmpty _
  rw [he,one_smul]
  have hc : chain A ((family A).onBasis a default) = CompactOS.empty (zeroRank A) := by
    unfold chain Cartesian.Family.onBasis a CompactOS.empty
    dsimp only
    congr 1
    exact Subsingleton.elim _ _
  rw [v,hc,vector_empty]

theorem shift (a : CompactOS.Chain (rank A)) {t : ℝ} (ht : 0 ≤ t) :
    states A (a.later ht) = evolution A t (states A a) := by
  simp only [states,Cartesian.Family.vectors,Cartesian.Family.combine,map_sum,map_smul]
  refine Finset.sum_congr rfl fun u _ => congrArg (_ • ·) ?_
  exact vector_later A (read A) (chain A ((family A).onBasis a u)) ht

end AllSectors

#print axioms AllSectors.basis_chain
#print axioms AllSectors.chain_mem
#print axioms AllSectors.dense
#print axioms AllSectors.total
#print axioms AllSectors.vacuum
#print axioms AllSectors.shift

end AperantonAudit
