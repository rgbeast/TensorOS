module

public import TensorOS.LaplaceCriterion

@[expose] public section

/-!
# Hahn–Banach on the space of Fourier–Laplace representatives

The transform bound makes evaluation independent of all choices of a
compact ordered preimage. Extension to an ambient tempered distribution
retains every relation with a representative, including zero tests.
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
open JointVacuum (relative TailSupport ShiftInvariant)
open Forward (carrier complexPhase phase_interior)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {S : Distributions r}
namespace Laplace
variable {f g : ZeroTest n} {p q : RawTest n} {T : JointVacuum.Functional n}

/-- Euclidean tests with closed support in the indicated set. -/
def inside (V : Set (Events n)) : Submodule ℂ (ZeroTest n) where
  carrier := {f | tsupport ⇑f.val ⊆ V}
  zero_mem' := by simp
  add_mem' := fun h k => (tsupport_add _ _).trans (union_subset h k)
  smul_mem' := by
    intro c f h
    have hs : tsupport ⇑(c • f).val ⊆ tsupport ⇑f.val :=
      tsupport_comp_subset (g := fun z : ℂ => c * z) (mul_zero _) _
    exact hs.trans h

structure Bound (L : ZeroTest n →L[ℂ] ℂ) (P : Seminorm ℂ (RawTest n)) : Prop where
  continuous : Continuous P
  estimate : ∀ f p, Represents f p → ‖L f‖ ≤ P p

variable {L : ZeroTest n →L[ℂ] ℂ} {P : Seminorm ℂ (RawTest n)}

/-- Keep both sides of the Fourier–Laplace relation. No continuous choice of
a representative or a preimage is needed. -/
def graph (E : Submodule ℂ (ZeroTest n)) : Submodule ℂ (ZeroTest n × RawTest n) where
  carrier := {x | Represents x.1 x.2 ∧ x.1 ∈ E}
  zero_mem' := ⟨zero n (fun _ _ => rfl),E.zero_mem⟩
  add_mem' := fun h k => ⟨h.1.add k.1,E.add_mem h.2 k.2⟩
  smul_mem' := fun c _ h => ⟨h.1.smul c,E.smul_mem c h.2⟩

/-- Hahn–Banach using only probes in a subspace E. Domination by a seminorm of
the second projection forces the extension to vanish on the entire first axis. -/
theorem extend_on {E : Submodule ℂ (ZeroTest n)} (hc : Continuous P)
    (hb : ∀ f p, Represents f p → f ∈ E → ‖L f‖ ≤ P p) :
    ∃ W : Dist n, (∀ f p, Represents f p → f ∈ E → W p = L f) ∧
      ∀ p, ‖W p‖ ≤ P p := by
  let X := ZeroTest n × RawTest n
  let ℓ : graph E →ₗ[ℂ] ℂ :=
    L.toLinearMap.comp ((LinearMap.fst ℂ _ _).comp (graph E).subtype)
  let ρ : Seminorm ℂ X := P.comp (LinearMap.snd ℂ _ _)
  have h : ∀ x : graph E, ‖ℓ x‖ ≤ ρ x.val := fun x => hb _ _ x.property.1 x.property.2
  obtain ⟨w,hw,he⟩ := Module.Dual.exists_extension_of_le_seminorm (graph E) ℓ (p := ρ) h
  let v : RawTest n →ₗ[ℂ] ℂ := w.comp (LinearMap.inr ℂ _ _)
  have hv (p) : ‖v p‖ ≤ P p := he (0,p)
  have ht : Continuous v := by
    apply continuous_of_continuousAt_zero v
    rw [ContinuousAt,map_zero]
    exact squeeze_zero_norm hv (by simpa using hc.tendsto 0)
  refine ⟨⟨v,ht⟩,?_,hv⟩
  intro f p hp hs
  have hz : w (f,0) = 0 := norm_le_zero_iff.mp ((he (f,0)).trans_eq (map_zero P))
  change w (0,p) = L f
  rw [← zero_add (w _),← hz,← map_add]
  simpa only [Prod.mk_add_mk,add_zero,zero_add] using
    (show w (f,p) = L f from hw ⟨(f,p),hp,hs⟩)

theorem Bound.extend (b : Bound L P) : ∃ W : Dist n, ∀ f p, Represents f p → W p = L f := by
  obtain ⟨W,hW,_⟩ := extend_on (L := L) (E := ⊤) b.continuous
    (fun f p h _ => b.estimate f p h)
  exact ⟨W,fun f p h => hW f p h trivial⟩

end Laplace

end TensorOS
