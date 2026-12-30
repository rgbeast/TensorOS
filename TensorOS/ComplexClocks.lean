module

public import TensorOS.TimeCharts

@[expose] public section

/-!
# Regularity and Euclidean trace after gluing the complex time charts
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
namespace Chronos
open Gaps Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}
variable {δ ε : ℝ} {i : Fin (n+1) → Index r}
  {z : Fin (n+1) → ℂ} {x : Events (n+1)}

lemma admitted.near (h : admitted z δ) : ∀ᶠ u in 𝓝 z, admitted u δ := by
  filter_upwards [((gaps_diff δ).continuous.tendsto z).eventually
    ((Newton.times_open _).eventually_mem h.2.2)] with u hu
  exact ⟨h.1,h.2.1,hu⟩

variable (H : OrderedDensity S A) (et : E1a S) (h : Branches A i (Gaps.all n))
include H et h

theorem combined_diff (x : Events (n+1)) (hz : z ∈ tube (n+1)) :
    DifferentiableAt ℂ (combined A i x) z := by
  obtain ⟨δ,hd⟩ := exists_admitted hz
  have hu : DifferentiableAt ℂ (localValue A i δ x) z :=
    ((h.holomorphic hd.1 hd.2.1 x).differentiableAt
      ((Newton.times_open _).mem_nhds hd.2.2)).comp z (gaps_diff _ z)
  exact hu.congr_of_eventuallyEq (hd.near.mono fun _ hu => combined_eq H et h x hu)

theorem combined_cont (x : Events (n+1)) (hz : z ∈ tube (n+1)) :
    ContinuousAt (Function.uncurry (combined A i)) (x,z) := by
  obtain ⟨δ,hd⟩ := exists_admitted hz
  let f (u : Events (n+1) × (Fin (n+1) → ℂ)) := (u.1,gaps δ u.2)
  have hf : Continuous f := continuous_fst.prodMk ((gaps_diff δ).continuous.comp continuous_snd)
  have hu : ContinuousAt (Function.uncurry (localValue A i δ)) (x,z) :=
    (h.continuous hd.1 hd.2.1 x _ hd.2.2).comp (x := (x,z)) (f := f) hf.continuousAt
  apply hu.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto (x,z)).eventually hd.near] with p hp
  exact combined_eq H et h p.1 hp

theorem combined_real (x : Events (n+1)) {t : Fin (n+1) → ℝ} (ht : StrictMono t) :
    combined A i x (Newton.asComplex t) = A i (config x t) := by
  obtain ⟨δ,hd⟩ := exists_admitted (real_tube.mpr ht)
  let u := fun j => inc t j - 2*δ
  have he : gaps δ (Newton.asComplex t) = Newton.asComplex u := by
    funext j
    simp [gaps,offset,inc,u,Newton.asComplex]
  have hu : Newton.positive u := by
    have ht' := hd.2.2
    rw [he] at ht'
    exact fun j => right_real.mp (ht' j)
  rw [combined_eq H et h x hd,localValue,he,h.real hd.1 hd.2.1 _ _ hu]
  exact scheduled_eq H et i x hd.1 hu fun j => by unfold u; rw [sub_add_cancel]

omit H et h in
lemma combined_spatial {x y : Events (n+1)}
    (hx : ∀ j, spatial (x j) = spatial (y j)) :
    combined A i x = combined A i y := by
  have he (δ : ℝ) : scheduled A i x (Gaps.all n) δ = scheduled A i y (Gaps.all n) δ := by
    funext t
    unfold scheduled
    apply congrArg (A i)
    funext j
    rw [config,config,hx j]
  funext u
  unfold combined
  split
  · rw [localValue,localValue,branch,branch,he]
  · rfl

omit H et h in
lemma combined_origin (x : Events (n+1)) {u : Fin (n+1) → ℂ} (he : inc z = inc u) :
    combined A i x z = combined A i x u := by
  classical
  let f (t : Fin n → ℂ) :=
    if p : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ offset δ t ∈ Newton.times (Fin n) then
      branch A i (Gaps.all n) p.choose x (offset p.choose t) else 0
  exact congrArg f he

end Chronos

end TensorOS
