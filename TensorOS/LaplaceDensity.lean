module

public import TensorOS.LocalWindow

@[expose] public section

/-!
# Density of Euclidean Laplace representatives in the relative Schwartz space

The representatives include the kernel of pointwise restriction to the closed
spectral cone. Their density is an equivalent linear form of Wick uniqueness.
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

namespace Laplace.Determining
variable (V : Determining n)

/-- The momentum projection of the graph of the restricted test relation. -/
def representatives : Submodule ℂ (RawTest n) :=
  (graph V.space).map (LinearMap.snd ℂ _ _)

lemma mem {p : RawTest n} {f : ZeroTest n} (h : Laplace.Represents f p) (hf : f ∈ V.space) :
    p ∈ V.representatives := ⟨(f,p),⟨h,hf⟩,rfl⟩

lemma determination {T U : JointVacuum.Functional n}
    (ht : Forward.Supported (afterFirst n) T) (hu : Forward.Supported (afterFirst n) U)
    (he : ∀ p ∈ V.representatives, relative T p = relative U p) : T = U := by
  have ht' : Forward.Represents (afterFirst n) (Forward.kernel (afterFirst n) T) T :=
    ⟨ht,ht.full_boundary,fun _ _ => rfl⟩
  have hu' : Forward.Represents (afterFirst n) (Forward.kernel (afterFirst n) U) U :=
    ⟨hu,hu.full_boundary,fun _ _ => rfl⟩
  apply ht'.extension.boundary_unique hu'.extension
  apply wick_unique ht'.extension.holomorphic hu'.extension.holomorphic
  apply V.determine (Window.kernel T) (Window.kernel U)
  intro f hf ho hv
  have ha := he (averaged hf ho) (V.mem (averaged_represents hf ho) hv)
  rw [averaged_pair,averaged_pair] at ha
  simpa only [mul_comm] using ha

theorem annihilator (W : Dist n) (h : ∀ p ∈ V.representatives, W p = 0) : W = 0 := by
  have ht : Forward.Supported (afterFirst n) (positions W) := by
    intro p _ hp
    rw [read_positions]
    exact h p (V.mem (zero n (fun u hu => (hp u hu).eq_of_nhds)) V.space.zero_mem)
  have hz : Forward.Supported (afterFirst n) 0 := fun _ _ _ => rfl
  have he : positions W = 0 := V.determination ht hz fun p hp =>
    (read_positions W p).trans (h p hp)
  apply ContinuousLinearMap.ext
  intro p
  rw [← read_positions W p,he]
  rfl

theorem dense : Dense (V.representatives : Set (RawTest n)) := by
  have hh := Tests.dense_of_zero (D := (V.representatives : Set (RawTest n)))
    (fun W hw => V.annihilator W hw)
  rwa [Submodule.span_eq] at hh

end Laplace.Determining

end TensorOS
