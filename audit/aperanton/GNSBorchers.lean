module

public import GNSRows

@[expose] public section

/-!
# The native Borchers action on a mixed basis word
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
open Complex (I)
open TensorWightman.Profile
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst (front matrix ProperMatrix Mat)
open TensorWightman.QFT.JointVacuum (act)
open TensorWightman.QFT.TensorLabels (coefficient)

open scoped Classical

def single (a : Fin n → FullChannelIdx4D) (f : Test n) : MCBorchersAlg FullChannelIdx4D :=
  DFinsupp.single ⟨n,a⟩ f

def coordinate (a : Fin n → (Σ s, Fin (A.secDim s))) (f : Test n) : MCBasisBorchersAlg A :=
  DFinsupp.single ⟨n,a⟩ f

lemma insert (a : Fin n → (Σ s, Fin (A.secDim s))) (f : Test n) :
    mcBasisEmbedAlg A (coordinate A a f) = single (A.basisChan ∘ a) f := by
  erw [coordinate,mcBasisEmbedAlg,DFinsupp.lsum_single]
  rfl

lemma coeff_self (u : (Σ s, Fin (A.secDim s))) :
    mcMinkBasisCoeff A (A.basisChan u) u = 1 := by
  change (phase θ _ * conj (phase θ _)).re * _ = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,A.hToBasis_basis]
  simp

lemma project_coordinate (a : Fin n → (Σ s, Fin (A.secDim s))) (f : Test n) :
    mcBasisProjAlg A (single (A.basisChan ∘ a) f) = coordinate A a f := by
  rw [single,mcBasisProjAlg,DFinsupp.lsum_single,LinearMap.sum_apply]
  let J := Fintype.piFinset (fun k => (A.toBasis (A.basisChan (a k))).support)
  have hj (u : Fin n → (Σ s, Fin (A.secDim s))) : u ∈ J ↔ u = a := by
    simp [J,funext_iff,A.hToBasis_basis]
  have he : J = {a} := Finset.ext fun u => (hj u).trans Finset.mem_singleton.symm
  change (∑ u ∈ J, ((∏ k, mcMinkBasisCoeff A (A.basisChan (a k)) (u k) : ℝ) : ℂ) •
    coordinate A u f) = _
  rw [he,Finset.sum_singleton]
  simp [coeff_self]

theorem borchers_action (i : Fin n → Index (rank A)) (u : (family A).Terms i)
    (L : ProperOrthochronousLorentz4) (f : Test n) :
    mcLorentzAlg A L (single (letters A i u) f) =
      ∑ l : (family A).Terms i, nativeEntry A i l u (embedLorentzWick L) •
        single (letters A i l) (schwartzLorentzN n L⁻¹ f) := by
  simp only [mcLorentzAlg,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.sub_apply,LinearMap.id_apply]
  erw [project_coordinate A ((family A).word i u),insert]
  simp only [letters,sub_self,map_zero,zero_add]
  erw [coordinate,mcBasisLorAlg,DFinsupp.lsum_single,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change mcBasisEmbedAlg A (nativeEntry A i l u (embedLorentzWick L) •
    coordinate A ((family A).word i l) (schwartzLorentzN n L⁻¹ f)) = _
  erw [map_smul,insert]

end AllSectors.GNS

#print axioms AllSectors.GNS.insert
#print axioms AllSectors.GNS.coeff_self
#print axioms AllSectors.GNS.project_coordinate
#print axioms AllSectors.GNS.borchers_action

end AperantonAudit
