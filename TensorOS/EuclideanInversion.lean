module

public import TensorOS.Cubature
public import TensorOS.InversionSequence
public import TensorOS.Correspondence

@[expose] public section

/-!
# Two universal sequences in opposite directions

The reverse quadrature at a given order evaluates only finitely many
Minkowski tests of that same order. Chart rotations may mix polarizations
and change the order of the fields, independently of the correlations.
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
open JointVacuum (relative TailSupport ShiftInvariant toRelative relative_read)
open Forward (carrier complexPhase phase_interior)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {S : Distributions r}
open JointVacuum (JointTest)
open Separated

theorem Boundary.canonical (b : Boundary S B) : Matches S (AnalyticData.canonical B) := by
  obtain ⟨F,hF,hr⟩ := b
  intro n i f hc hs
  rw [hF i f hc hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f.val x = 0
  · simp only [hx,mul_zero]
  have he : F i (wick x) = AnalyticData.canonical B i (wick x) :=
    (hr i).agrees (wick_mem.mpr (hs (subset_tsupport _ hx)))
  rw [euclideanTrace,euclideanTrace,he]

def euclideanApprox (i : Fin n → Index r) (f : ZeroTest n) (k : ℕ) (B : Kernels r) :=
  Cubature.sum k (fun x => gather (AnalyticData.canonical B) i x * f.val x)

theorem Boundary.euclidean_limit (b : Boundary S B) (v : E1 S) (p : E3 S)
    (i : Fin n → Index r) (f : ZeroTest n) :
    Tendsto (fun k => euclideanApprox i f k B) atTop (𝓝 (S i f)) := by
  have h : Matches S (AnalyticData.canonical B) := b.canonical
  obtain ⟨_,_,hr⟩ := b
  have hc : AnalyticData.Represents (AnalyticData.canonical B) B :=
    AnalyticData.canonical_represents hr.spectrum
  rw [gather_pair h hc v p]
  exact Cubature.convergence (gather_moderate h hc v p i) f

theorem FullBoundary.inversion (b : FullBoundary S B) (w : WightmanAxioms B)
    (i : Fin n → Index r) (F : JointTest n) :
    Tendsto (fun k => (factors i)⁻¹ * S i (Laplace.inverseTest F k)) atTop (𝓝 (B i F)) :=
  b.ordered.inversion i (w.kinematics.invariant i) F

theorem FullBoundary.euclidean_limit (b : FullBoundary S B) (w : WightmanAxioms B)
    (i : Fin n → Index r) (f : ZeroTest n) :
    Tendsto (fun k => euclideanApprox i f k B) atTop (𝓝 (S i f)) := by
  have h := (b.axioms w).1
  exact b.ordered.euclidean_limit h.invariance h.symmetry i f

end TensorOS
