module

public import TensorOS.ParameterVitali
public import TensorOS.SiteContinuation

@[expose] public section

/-!
# Continuous dependence on all real spatial variables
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
open Gaps
namespace Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}
variable {δ : ℝ} {ι : Type} [Fintype ι] {i : Fin n → Index r} {p : Marks ι n}

lemma spatial_cont : Continuous spatial :=
  continuous_id.sub (time_continuous.comp (continuous_apply 0))

lemma config_cont (t : Fin n → ℝ) : Continuous (fun x => config x t) :=
  continuous_pi fun j => (spatial_cont.comp (continuous_apply j)).add continuous_const

theorem scheduled_cont (h : OrderedDensity S A) (hd : 0 < δ)
    (i : Fin n → Index r) (p : Marks ι n) {t : ι → ℝ} (ht : Newton.positive t) :
    Continuous (fun x => scheduled A i x p δ t) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((h.continuous i).continuousAt ((chronological_open n).mem_nhds
      (positive hd x (p.safe hd ht)).1)).comp (f := fun x => config x (p.stamp δ t))
      (config_cont _).continuousAt

def branch (A : Schwinger r) (i : Fin n → Index r) (p : Marks ι n) (δ : ℝ)
    (x : Events n) := Newton.joint (scheduled A i x p δ)

theorem Uniform.holomorphic (h : Uniform A i p) (hd : 0 < δ) (hu : δ ≤ 1) (x : Events n) :
    DifferentiableOn ℂ (branch A i p δ x) (Newton.times ι) := by
  obtain ⟨_,_,_,_,he⟩ := h
  exact (he _ hd hu x).holomorphic

theorem Uniform.real (h : Uniform A i p) (hd : 0 < δ) (hu : δ ≤ 1)
    (x : Events n) (t : ι → ℝ) (ht : Newton.positive t) :
    branch A i p δ x (Newton.asComplex t) = scheduled A i x p δ t := by
  obtain ⟨_,_,_,_,he⟩ := h
  exact (he _ hd hu x).trace t ht

theorem Uniform.continuous (h : Uniform A i p) (H : OrderedDensity S A)
    (hd : 0 < δ) (hu : δ ≤ 1) (x : Events n) (z : ι → ℂ) (hz : z ∈ Newton.times ι) :
    ContinuousAt (Function.uncurry (branch A i p δ)) (x,z) := by
  refine parametric_continuity (Newton.times_open _) (Newton.real_determines _)
    (h.holomorphic hd hu) ?_ ?_ hz
  · obtain ⟨C,b,d,_,he⟩ := h
    let B (y : Events n) (w : ι → ℂ) := C * size ‖y‖ δ ^ b * ∏ j, Newton.factor d (w j)
    refine parametric_bounds (Newton.times_open _) (b := B) ?_ (fun y => (he _ hd hu y).bound)
    intro y w hw
    unfold Function.uncurry B
    apply ContinuousAt.mul
    · unfold size; fun_prop
    exact tendsto_finsetProd (f := fun j (p : Events n × (ι → ℂ)) => Newton.factor d (p.2 j))
      Finset.univ fun j _ => (Newton.factor_continuous d (hw j)).tendsto.comp
        (((continuous_apply j).comp continuous_snd).tendsto (y,w))
  rintro _ ⟨j,rfl⟩
  have ht : Newton.positive (Newton.sample ∘ j) := fun _ => Newton.sample_pos _
  simp_rw [h.real hd hu _ _ ht]
  exact scheduled_cont H hd i p ht

/-- Continuation of marked gaps, without a prescribed rate of boundary growth. -/
structure Branches (A : Schwinger r) (i : Fin n → Index r) (p : Marks ι n) : Prop where
  holomorphic : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ x,
    DifferentiableOn ℂ (branch A i p δ x) (Newton.times ι)
  real : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ x t, Newton.positive t →
    branch A i p δ x (Newton.asComplex t) = scheduled A i x p δ t
  continuous : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ x z, z ∈ Newton.times ι →
    ContinuousAt (Function.uncurry (branch A i p δ)) (x,z)

theorem Uniform.branches (h : Uniform A i p) (H : OrderedDensity S A) : Branches A i p :=
  ⟨fun {_} hd => h.holomorphic hd,fun {_} hd => h.real hd,fun {_} hd => h.continuous H hd⟩

end Sites

end TensorOS
