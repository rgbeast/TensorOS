module

public import AllInput

@[expose] public section

/-!
# Full and symmetrized native Gram matrices for every representation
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

abbrev Gen := (family A).Generator

def chain (a : Gen A) : CompactOS.Chain (zeroRank A) :=
  ⟨a.size,label A ∘ a.labels,a.slab⟩

abbrev native (a : Gen A) : MCPChain FullChannelIdx4D := toChain (read A) (chain A a)

def v (a : Gen A) := vector A (read A) (chain A a)

abbrev states := (family A).vectors (v A)

theorem pair (a b : Gen A) :
    mcPairVal M θ (native A a) (native A b) = (family A).kernel (data A) a b := by
  rw [native,native,mcPairVal,same_word,same_pair]
  have hp : (∏ i : Fin (native A a).1, θ ((native A a).2.1 (Fin.rev i))) =
      (family A).parityOf a.labels :=
    Equiv.prod_comp Fin.revPerm (fun i => θ (A.basisChan (a.labels i)))
  rw [hp]
  have hw : read A ∘ joined (chain A a).labels (chain A b).labels =
      A.basisChan ∘ joined a.labels b.labels := by
    let L : (family A).Label → FullChannelIdx4D := fun i => A.basisChan i
    change _ = L ∘ joined a.labels b.labels
    simp only [joined,Lists.Cut.join_map]
    rfl
  rw [hw]
  rfl

theorem vector_value (a b : Gen A) :
    ⟪v A a,v A b⟫_ℂ = (mcKern M θ (native A a) (native A b) : ℂ) := by
  rw [v,v,vector,vector,Cx.inner_ofReal,osEmbed_inner]
  change ((mcForm M θ (Finsupp.single (native A a) 1)
    (Finsupp.single (native A b) 1) : ℝ) : ℂ) = _
  rw [mcForm_single,one_mul,one_mul]

theorem hermitian_value (a b : Gen A) :
    ⟪v A a,v A b⟫_ℂ = (family A).hermitian (data A) a b := by
  have h (a b : Gen A) : ((mcPairVal M θ (native A a) (native A b)).re : ℂ) =
      mcPairVal M θ (native A a) (native A b) :=
    Complex.ext rfl (mcPairVal_im_eq_zero_of_real A.hReal_mix _ _).symm
  have hc := congrArg (conj : ℂ → ℂ) (h b a)
  rw [Complex.conj_ofReal] at hc
  rw [vector_value,mcKern,Cartesian.Family.hermitian,← pair,← pair,← hc,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,h]

include r in
theorem kernel_value (a b : Gen A) :
    ⟪v A a,v A b⟫_ℂ = (family A).kernel (data A) a b :=
  (vector_value A a b).trans ((mcPairVal_symm_of_perm_theta A.hmc_os.1
    A.hPerm_mix r A.hReal_mix _ _).2.trans (pair A a b))

theorem weak : CompactOS.Weak (arrays A) :=
  (invariant A).weak_iff.mpr ⟨matrix_of_vectors (v A) (hermitian_value A),uniform A⟩

include r in
theorem strong : CompactOS.Axioms (arrays A) :=
  (invariant A).axioms_iff.mpr ⟨matrix_of_vectors (v A) (kernel_value A r),uniform A⟩

theorem inner_states (a b : CompactOS.Chain (rank A)) :
    ⟪states A a,states A b⟫_ℂ = gram (hermitianPart (arrays A)) a b :=
  (Cartesian.Family.inner_vectors (hermitian_value A) a b).trans
    (Cartesian.Family.gram_projected (invariant A) a b).symm

include r in
theorem full_states (a b : CompactOS.Chain (rank A)) :
    ⟪states A a,states A b⟫_ℂ = gram (arrays A) a b :=
  (Cartesian.Family.inner_vectors (kernel_value A r) a b).trans
    ((family A).gram_lift (data A) a b).symm

end AllSectors

#print axioms AllSectors.pair
#print axioms AllSectors.hermitian_value
#print axioms AllSectors.kernel_value
#print axioms AllSectors.weak
#print axioms AllSectors.strong
#print axioms AllSectors.inner_states
#print axioms AllSectors.full_states

end AperantonAudit
