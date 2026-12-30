module

public import AllLinks

@[expose] public section

/-!
# Two-way agreement and the reconstruction of a bare system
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

open ComponentData (PointwiseLocal WightmanAxioms Clustering)
open TensorWightman.QFT.Scalar.TimeFirst (pull)

structure Agreement (A : MCTensorSO4System S M θ) (r : Lift.Covariance M θ)
    (X : Distributions (rank A)) (B : Kernels (rank A)) : Prop where
  euclidean : ∀ {n : ℕ} (a : Fin n → FullChannelIdx4D) (f : OffDiagSchwartzSubmodule n),
    M n a f = ∑ t : Terms A a, coeff A t * X (source A t) (flatTest f)
  analytic : ∀ {m : ℕ} (a : Fin (m+1) → FullChannelIdx4D),
    Forward.Represents (afterFirst (m+1)) (liftKernel A r a) (decoded A B a)
  tempered : ∀ {n : ℕ} (a : Fin n → FullChannelIdx4D), pull (W A r n a) = decoded A B a
  converse : ∀ {n : ℕ} (i : Fin n → Index (rank A)), factors i • B i =
    (family A).combine (fun a => normalized A r (A.basisChan ∘ a)) i
  same_span : ∀ n,
    Submodule.span ℂ (range (fun i : Fin n → Index (rank A) => B i)) =
    Submodule.span ℂ (range (fun a : Fin n → FullChannelIdx4D => pull (W A r _ a)))

def EquivalentStates (A : MCTensorSO4System S M θ) {X : Distributions (rank A)} (h : Basic X) :=
  ∃! U : (E2.Space h.positive) ≃ₗᵢ[ℂ] space A,
      (∀ a : CompactOS.Chain (rank A), U (E2.vector h.positive a.packet) = states A a) ∧
      U (E2.omega h.positive) = unitVector A ∧
      ∀ t : ℝ, 0 ≤ t → ∀ z, U (E2.heat h.positive h.invariance.translation t z) =
        evolution A t (U z)

theorem agreement {X : Distributions (rank A)} {B : Kernels (rank A)}
    (e : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A))
    (b : FullBoundary X B) (h : Basic X) (k : Kinematics B) : Agreement A r X B :=
  ⟨euclidean A e,represents A r e b,pull_eq A r e b k,reverse A r e b k h,equality A r e b k h⟩

theorem reconstruct :
    ∃! X : Distributions (rank A), @Eq (CompactOS.Data (rank A))
      (CompactOS.restrict X) (arrays A) ∧ OriginalGrowth X ∧ ChannelShell X ∧
      ∃ h : Basic X, EquivalentStates A h ∧
        ∃! B : Kernels (rank A), FullBoundary X B ∧ Kinematics B ∧ OutputGrowth B ∧
          PointwiseLocal B ∧ Agreement A r X B ∧
          ∀ s : ℝ, 0 < s → (E2.SimpleOn ⊤ (unitVector A) (evolution A s) ↔ Clustering B) := by
  obtain ⟨Y,⟨e,h,g,D,⟨b,k,t,l,_⟩,_⟩,_⟩ := CompactOS.reconstruct (strong A r)
  have u := e.trans (fixed_part A r)
  refine ⟨Y,⟨e,g,?_,h,unitary A u h,D,⟨b,k,t,l,agreement A r e b h k,
    fun _ => cluster A u b h⟩,fun _ z => z.1.unique b⟩,fun _ z => restrict_injective
      (z.1.trans e.symm)⟩
  apply Shell.core_iff.mp
  rw [e]
  exact all_channels A

/-- The bare input always determines a time-covariant representative.
The original word evaluations are recovered exactly when the original
pairing is positive as a complex matrix kernel. -/
theorem reconstruct_bare :
    ∃! X : Distributions (rank A), @Eq (CompactOS.Data (rank A))
      (CompactOS.restrict X) (hermitianPart (arrays A)) ∧
      (@Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A) ↔
        Reconstruction.MatrixPositive (mcPairVal M θ)) ∧
      OriginalGrowth X ∧ ChannelShell X ∧
      ∃ h : Basic X, EquivalentStates A h ∧
        ∃! B : Kernels (rank A), FullBoundary X B ∧ Kinematics B ∧ OutputGrowth B ∧
          PointwiseLocal B ∧ Agreement (canonical A) (covariance A) X B ∧
          ∀ s : ℝ, 0 < s → (E2.SimpleOn ⊤ (unitVector A) (evolution A s) ↔ Clustering B) := by
  obtain ⟨Y,⟨e,g,p,h,_,D,⟨b,k,t,l,f,_⟩,_⟩,_⟩ :=
    reconstruct (canonical A) (covariance A)
  have u := e.trans (arrays_eq A)
  refine ⟨Y,⟨u,?_,g,p,h,unitary A u h,D,⟨b,k,t,l,f,fun _ => cluster A u b h⟩,
    fun _ z => z.1.unique b⟩,fun _ z => restrict_injective (z.1.trans u.symm)⟩
  rw [native_iff A]
  exact ⟨fun d => (full_iff A).mp (((weak A).fixed_iff.mp (u.symm.trans d)).positive),
    fun c => u.trans (fixed_part A c).symm⟩

theorem gapped {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ)
    (p : E2.BoundOn ⊤ (unitVector A) (evolution A (s/2)) (Real.exp (-(s*μ)))) :
    ∃! X : Distributions (rank A), @Eq (CompactOS.Data (rank A))
      (CompactOS.restrict X) (hermitianPart (arrays A)) ∧ Euclidean X ∧ OriginalGrowth X ∧
        ∃! B : Kernels (rank A), FullBoundary X B ∧ OutputGrowth B ∧
          Agreement (canonical A) (covariance A) X B ∧
          ∃ w : WightmanAxioms B, EnergyGap w μ := by
  obtain ⟨Y,⟨e,_,g,_,h,_,D,⟨b,k,t,_,f,_⟩,_⟩,_⟩ := reconstruct_bare A
  have eg := (grid A e h hs μ).mp p
  have he := h.gapped eg hs hμ
  have w : WightmanAxioms D :=
    ⟨k.normalized,k.positivity,k.covariance,k.locality,k.spectrum,(b.cluster_iff h).mp he.cluster⟩
  exact ⟨Y,⟨e,he,g,D,⟨b,t,f,w,(b.gap w hs μ).mpr eg⟩,fun _ z => z.1.unique b⟩,
    fun _ z => restrict_injective (z.1.trans e.symm)⟩

end AllSectors

#print axioms AllSectors.agreement
#print axioms AllSectors.reconstruct
#print axioms AllSectors.reconstruct_bare

#print axioms AllSectors.gapped

end AperantonAudit
