module

public import TensorOS.AnalyticAtlas
public import TensorOS.OsterwalderSchrader

@[expose] public section

/-!
# The Wick pairing on all Schwartz tests flat at coincidence

The same holomorphic representative on the union of the rotated and
reordered tubes gives the spectral boundary and every flat pairing.
Only the values off the coincidence set are fixed by the pairings.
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
namespace Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F : AnalyticData.Family r}
variable {B : ComponentData.Kernels r} {x : Events n}

/-- Extend the local distribution identity without a support restriction. -/
theorem gather_pair (h : Matches S F) (hr : AnalyticData.Represents F B)
    (e : E1 S) (e₃ : E3 S) (i : Fin n → Index r) (f : ZeroTest n) :
    S i f = ∫ x, gather F i x * f.val x :=
  fromOrdered_pair (h.density (represented_holomorphic hr)) e e₃ i (gather_moderate h hr e e₃ i) f

end Separated

open ComponentData (Kernels WightmanAxioms TestPacket)
open Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {B C : Kernels r} {F : AnalyticData.Family r}

/-- Full Euclidean Wick identity, including absolute integrability and
a polynomial bound off the coincidence set for each fixed component. -/
structure WickPair (S : Distributions r) (F : AnalyticData.Family r) : Prop where
  analytic : ∀ {n : ℕ} (i : Fin n → Index r), AnalyticOnNhd ℂ (F i) (rotated n)
  moderate : ∀ {n : ℕ} (i : Fin n → Index r), Moderate (euclideanTrace F i)
  integrable : ∀ {n : ℕ} (i : Fin n → Index r) (f : ZeroTest n),
    Integrable (fun x => euclideanTrace F i x * f.val x)
  pair : ∀ {n : ℕ} (i : Fin n → Index r) (f : ZeroTest n),
    S i f = ∫ x, euclideanTrace F i x * f.val x

def FullBoundary (S : Distributions r) (B : Kernels r) :=
  ∃ F : AnalyticData.Family r, WickPair S F ∧ AnalyticData.Represents F B

theorem FullBoundary.ordered (h : FullBoundary S B) : Boundary S B := by
  obtain ⟨F,hw,hr⟩ := h
  exact ⟨F,fun i f _ _ => hw.pair i f,hr⟩

theorem Boundary.full (h : Boundary S B) (e : E1 S) (e₃ : E3 S) : FullBoundary S B := by
  obtain ⟨F,hm,hr⟩ := h
  have he := fun {n} (i : Fin n → Index r) =>
    atlas_trace hm (represented_holomorphic hr) e e₃ i
  refine ⟨atlas F,⟨fun i => atlas_analytic hm hr e e₃ i,?_,?_,?_⟩,
    atlas_represents hm hr e e₃⟩
  · intro n i
    rw [he i]
    exact gather_moderate hm hr e e₃ i
  · intro n i f
    rw [he i]
    exact (gather_moderate hm hr e e₃ i).integrable f
  · intro n i f
    rw [he i]
    exact gather_pair hm hr e e₃ i f

theorem FullBoundary.unique (h : FullBoundary S B) (k : FullBoundary S C) : @B = @C :=
  h.ordered.unique k.ordered

/-- Tensor OS reconstruction with the identity on the *entire* flat test space. -/
theorem tensor_os (e : Euclidean S) (g : OSGrowth S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B := by
  obtain ⟨B,⟨hb,ha⟩,_⟩ := reconstruction e g
  exact ⟨B,⟨hb.full e.invariance e.symmetry,ha⟩,fun _ h => h.1.ordered.unique hb⟩

theorem tensor_os_operators (e : Euclidean S) (g : OSGrowth S) :
    ∃ X : OperatorTheory.System r, FullBoundary S X.kernels ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : OperatorTheory.System r, Y.Matches X.kernels →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  obtain ⟨X,hb,h⟩ := operator_reconstruction e g
  exact ⟨X,hb.full e.invariance e.symmetry,h⟩

end TensorOS
