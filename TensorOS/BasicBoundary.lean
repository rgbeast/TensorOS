module

public import TensorOS.DiagonalEquivalence
public import TensorOS.LaplaceEquivalence
public import TensorWightman.PointwiseSupport

@[expose] public section

/-!
# Reconstruction before the cluster axiom

The existence test is exact for the other Wightman axioms. Positivity
and spectrum survive even if the translation-invariant subspace is
larger than the vacuum line. With a partner in hand, the two cluster
properties are equivalent.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS
open ComponentData (Kernels Kinematics Clustering PointwiseLocal WightmanAxioms)
open EuclideanStates (Windows allTimes)
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {B : Kernels r}

/-- A spectral boundary with ordered Wick data already satisfies the
remaining kinematic axioms under E0–E3. -/
theorem Boundary.kinematics (b : Boundary S B) (h : Basic S) : Kinematics B := by
  obtain ⟨F,hm,hr⟩ := b
  have hf : Holomorphic F := represented_holomorphic hr
  let V : Windows (Index r) := fun {_} _ => allTimes _
  exact (hr.kinematics_iff V).mp ⟨hm.normalized hf h.normalized,
    h.invariance.covariant hm hf, E3.locality h.symmetry h.invariance hm hr.regular,
    E2.positive h.positive hm hf V⟩

/-- This includes tests whose closed support can touch the null cone. -/
theorem Boundary.pointwise_local (b : Boundary S B) (h : Basic S) : PointwiseLocal B :=
  (b.kinematics h).pointwise_local

/-- Full mixed distributions and all difference-spectrum constraints,
without a simple vacuum assumption or a uniform arity bound. -/
theorem Basic.laplace_iff (h : Basic S) : LaplaceBound S ↔
    ∃! B : Kernels r, FullBoundary S B ∧ Kinematics B := by
  constructor
  · intro g
    obtain ⟨F,hm,hr⟩ := extends_iff.mp g.extension
    have hb : Boundary S (AnalyticData.Regular.boundary hr) := ⟨F,hm,hr.represents⟩
    exact ⟨_,⟨hb.full h.invariance h.symmetry,hb.kinematics h⟩,
      fun _ k => k.1.ordered.unique hb⟩
  · rintro ⟨_,⟨hb,_⟩,_⟩
    exact hb.ordered.laplace h.invariance

theorem FullBoundary.cluster_iff (b : FullBoundary S B) (h : Basic S) :
    E4 S ↔ Clustering B := by
  constructor
  · intro e
    obtain ⟨D,⟨hd,hw⟩,_⟩ := (h.with_cluster e).reconstruct b.extendsWord
    exact (hd.unique b.ordered) ▸ hw.cluster
  · intro c
    have k := b.ordered.kinematics h
    have w : WightmanAxioms B :=
      ⟨k.normalized,k.positivity,k.covariance,k.locality,k.spectrum,c⟩
    intro n m
    exact (b.axioms w).1.cluster

theorem tensor_os_basic (h : Basic S) (g : OriginalGrowth S) :
    ∃! B : Kernels r, FullBoundary S B ∧ Kinematics B ∧ OutputGrowth B := by
  obtain ⟨B,⟨hb,hk⟩,_⟩ := h.laplace_iff.mp
    (g.linear.laplace h.normalized h.invariance h.positive)
  exact ⟨B,⟨hb,hk,(hb.ordered.growth g.linear h.normalized h.invariance h.positive).original⟩,
    fun _ a => a.1.unique hb⟩

end TensorOS
