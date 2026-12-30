module

public import NamedRotation

@[expose] public section

/-!
# Comparison on every word of scalar, pseudoscalar, stress and curvature channels

A component with the oriented tuple (0,1,2,3) recovers each pseudoscalar
insertion with coefficient one, even in words with several insertions.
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

lemma read_agreement (e : @Eq (CompactOS.Data namedRank) (CompactOS.restrict X) (namedInput M))
    (a : Fin n → CurvatureChannelTag4D) (f : OffDiagSchwartzSubmodule n) :
    X (readTag ∘ a) (flatTest f) = M n (select ∘ (readTag ∘ a)) f := by
  have h := congrArg (fun P : CompactOS.Data namedRank =>
    P (readTag ∘ a) ((convertTest n).symm f)) e
  rw [named_apply,amp_read,one_mul] at h
  exact h

structure SameValues (A : MCTensorSO4System S M θ)
    (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)
    (X : Distributions namedRank) (B : Kernels namedRank) : Prop where
  euclidean : ∀ {n : ℕ} (a : Fin n → CurvatureChannelTag4D) (f : OffDiagSchwartzSubmodule n),
    X (readTag ∘ a) (flatTest f) = M n (embedTag4D ∘ a) f
  analytic : ∀ {m : ℕ} (a : Fin (m+1) → CurvatureChannelTag4D),
    EqOn (liftKernel A r (embedTag4D ∘ a)) (AnalyticData.canonical B (readTag ∘ a))
      (tube (m+1))
  tempered : ∀ {n : ℕ} (a : Fin n → CurvatureChannelTag4D) (f : Test n),
    W A r n (embedTag4D ∘ a) f = B (readTag ∘ a) (transport n f)
  limit : ∀ {m : ℕ} (a : Fin (m+1) → CurvatureChannelTag4D) (f : Test (m+1)),
    Tendsto (fun y : Events (m+1) =>
      ∫ x, f x * liftKernel A r (embedTag4D ∘ a) (Forward.point x y))
      (𝓝[Forward.Directions (afterFirst (m+1))] 0) (𝓝 (W A r (m+1) (embedTag4D ∘ a) f))

theorem same_values (e : @Eq (CompactOS.Data namedRank) (CompactOS.restrict X) (namedInput M))
    (b : FullBoundary X B) (h : Kinematics B) : SameValues A r X B := by
  have hv {n : ℕ} (a : Fin n → CurvatureChannelTag4D) (f : Test n) :
      W A r n (embedTag4D ∘ a) f = B (readTag ∘ a) (transport n f) := by
    have hh := matched_boundary A r b.ordered h (readTag ∘ a) (read_agreement e a) f
    rw [read_scale,one_mul,read_select] at hh
    exact hh
  obtain ⟨F,hF,u⟩ := b.ordered
  have ht {m : ℕ} (a : Fin (m+1) → CurvatureChannelTag4D) :
      EqOn (liftKernel A r (embedTag4D ∘ a)) (F (readTag ∘ a)) (tube (m+1)) := by
    have hh := matched_tube A r hF (represented_holomorphic u) (readTag ∘ a) (read_agreement e a)
    simp only [read_scale,one_mul,read_select] at hh
    exact hh
  refine ⟨?_,fun a => (ht a).trans (u _).agrees,hv,?_⟩
  · intro n a f
    rw [← read_select a]
    exact read_agreement e a f
  intro m a f
  rw [hv]
  apply ((u _).boundary f).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Forward.pairing]
  apply integral_congr_ae
  filter_upwards with x
  rw [ht a (Forward.point_mem x hy),mul_comm]

theorem named_reconstruction :
    ∃! X : Distributions namedRank,
      @Eq (CompactOS.Data namedRank) (CompactOS.restrict X) (namedInput M) ∧
      Basic X ∧ OriginalGrowth X ∧
      ∃! B : Kernels namedRank, FullBoundary X B ∧ Kinematics B ∧
        OutputGrowth B ∧ ComponentData.PointwiseLocal B ∧
        (Cluster (namedInput M) ↔ ComponentData.Clustering B) ∧ SameValues A r X B := by
  obtain ⟨Y,⟨e,h,g,D,⟨b,k,t,l,c⟩,_⟩,_⟩ := CompactOS.reconstruct (named_axioms A r)
  refine ⟨Y,⟨e,h,g,D,⟨b,k,t,l,c,same_values A r e b k⟩,?_⟩,?_⟩
  · exact fun _ hd => hd.1.unique b
  exact fun _ hy => restrict_injective (hy.1.trans e.symm)

theorem named_limits (a : Fin (m+1) → CurvatureChannelTag4D) (f : Test (m+1)) :
    Tendsto (fun y : Events (m+1) =>
      ∫ x, f x * liftKernel A r (embedTag4D ∘ a) (Forward.point x y))
      (𝓝[Forward.Directions (afterFirst (m+1))] 0) (𝓝 (W A r (m+1) (embedTag4D ∘ a) f)) := by
  obtain ⟨_,⟨_,_,_,_,⟨_,_,_,_,_,c⟩,_⟩,_⟩ := named_reconstruction A r
  exact c.limit a f

#print axioms read_agreement
#print axioms same_values
#print axioms named_reconstruction
#print axioms named_limits

end AperantonAudit
