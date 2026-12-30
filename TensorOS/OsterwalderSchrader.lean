module

public import TensorOS.BoundaryWard

@[expose] public section

/-!
# Tensor Osterwalder–Schrader reconstruction in four spacetime dimensions

Mixed finite-rank Hermitian bosonic tensor fields are allowed. The
OS II growth constants are local to finite sets of species. Analytic
continuation and spectral support are conclusions of the theorem.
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
open ComponentData (Kernels WightmanAxioms TestPacket)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r}

/-- The analytic conclusion uses neither permutation symmetry nor clustering. -/
theorem OSGrowth.extension (g : OSGrowth S) (unit : Normalized S) (h₁ : E1 S) (h₂ : E2 S) :
    Extends S := by
  obtain ⟨_,_,_,ha,h⟩ := g.time_boundary unit h₁ h₂
  exact h.extend ha (h.stable ha h₁)

/-- There is a unique hierarchy of tempered spectral boundary values
representing all the ordered Euclidean pairings. -/
theorem OSGrowth.continuation (g : OSGrowth S) (unit : Normalized S) (h₁ : E1 S) (h₂ : E2 S) :
    ∃! B : Kernels r, Boundary S B := by
  obtain ⟨F,hm,hr⟩ := extends_iff.mp (g.extension unit h₁ h₂)
  have hb : Boundary S (AnalyticData.Regular.boundary hr) :=
    ⟨F,hm,AnalyticData.Regular.represents hr⟩
  exact ⟨_,hb,fun _ h => Boundary.unique h hb⟩

/-- Euclidean distributions satisfying the tensor axioms and the growth
condition determine the Wightman hierarchy in the TensorWightman interface. -/
theorem reconstruction (e : Euclidean S) (g : OSGrowth S) :
    ∃! B : Kernels r, Boundary S B ∧ WightmanAxioms B :=
  e.reconstruct (g.extension e.normalized e.invariance e.positive)

/-- The corresponding cyclic operator realization, unique up to the
vacuum-preserving unitary intertwiner. -/
theorem operator_reconstruction (e : Euclidean S) (g : OSGrowth S) :
    ∃ X : OperatorTheory.System r, Boundary S X.kernels ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : OperatorTheory.System r, Y.Matches X.kernels →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U :=
  e.operators (g.extension e.normalized e.invariance e.positive)

end TensorOS
