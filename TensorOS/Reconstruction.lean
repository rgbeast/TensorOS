module

public import TensorOS.Locality

@[expose] public section

/-!
# Conditional tensor Osterwalder–Schrader reconstruction

The additional analytic condition is entirely componentwise. It asks
for a represented trace on each open ordered patch with tube growth
bounds. There is no compatibility hypothesis on different continuation
choices and there are no spectral, covariance, locality or positivity
hypotheses on a Minkowski boundary.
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
open MeasureTheory
open ComponentData (Kernels WightmanAxioms TestPacket)
open AnalyticData (Regular Represents Controlled)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F : AnalyticData.Family r}

/-- Bosonic Euclidean data. Tempered continuity on the zero-diagonal
subspace belongs to the type of S. This does not impose the additional
OS II growth condition across arities. -/
structure Euclidean (S : Distributions r) : Prop extends Input S where
  symmetry : E3 S

/-- The analytic problem left by the reduction, for one fixed word. -/
def ExtendsWord (S : Distributions r) (i : Fin n → Index r) : Prop :=
  ∃ G : ComplexPoints n → ℂ, Controlled G ∧
    ∀ f : ZeroTest n, HasCompactSupport ⇑f.val → tsupport ⇑f.val ⊆ chronological n →
      S i f = ∫ x, (factors i * G (wick x)) * f.val x

def Extends (S : Distributions r) : Prop := ∀ {n : ℕ} (i : Fin n → Index r), ExtendsWord S i

theorem extends_iff : Extends S ↔ ∃ F : AnalyticData.Family r, Matches S F ∧ Regular F := by
  classical
  refine ⟨fun ha => ?_,fun ⟨F,hm,hr⟩ {_} i => ⟨F i,hr i,hm i⟩⟩
  choose G hG using fun (n : ℕ) (i : Fin n → Index r) => ha i
  exact ⟨fun i => G _ i,fun i => (hG _ i).2,fun i => (hG _ i).1⟩

theorem Euclidean.reconstruct (h : Euclidean S) (ha : Extends S) :
    ∃! B : Kernels r, Boundary S B ∧ WightmanAxioms B := by
  obtain ⟨F,hm,hr⟩ := extends_iff.mp ha
  exact h.toInput.reconstruct hm hr (E3.locality h.symmetry h.invariance hm hr)

theorem Euclidean.reconstruction_iff (h : Euclidean S) :
    Extends S ↔ ∃! B : Kernels r, Boundary S B ∧ WightmanAxioms B := by
  refine ⟨h.reconstruct,fun ⟨B,⟨⟨F,hm,hb⟩,_⟩,_⟩ => ?_⟩
  exact extends_iff.mpr ⟨F,hm,hb.regular⟩

theorem Euclidean.operators (h : Euclidean S) (ha : Extends S) :
    ∃ X : OperatorTheory.System r, Boundary S X.kernels ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : OperatorTheory.System r, Y.Matches X.kernels →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  obtain ⟨F,hm,hr⟩ := extends_iff.mp ha
  obtain ⟨X,hb,hd,hj,hu⟩ :=
    h.toInput.operators hm hr (E3.locality h.symmetry h.invariance hm hr)
  exact ⟨X,⟨F,hm,hb⟩,hd,hj,hu⟩

end TensorOS
