module

public import TensorOS.ClockDifferences

@[expose] public section

/-!
# Gluing complex time charts on the full ordered tube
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
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}
variable {δ ε : ℝ} {i : Fin (n+1) → Index r}
  {z : Fin (n+1) → ℂ} {x : Events (n+1)}
open scoped Classical

def tube (n : ℕ) := {z : Fin n → ℂ | StrictMono (fun i => (z i).re)}

def Margin (δ : ℝ) (z : Fin n → ℂ) := ∀ i j, i < j → (z i).re + δ ≤ (z j).re

lemma margin_mem {z : Fin n → ℂ} (hd : 0 < δ) (h : Margin δ z) : z ∈ tube n :=
  fun i j hij => (lt_add_of_pos_right _ hd).trans_le (h i j hij)

lemma margin_exists {z : Fin n → ℂ} (hz : z ∈ tube n) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ Margin δ z := by
  have h : ∀ᶠ d in 𝓝 (0:ℝ), Margin d z := by
    unfold Margin
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i < j
    · have he : (z i).re + 0 < (z j).re := by simpa using hz hij
      have hc : Continuous (fun d => (z i).re + d) := continuous_const.add continuous_id
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he)] with d hd
      exact fun _ => hd.le
    exact Eventually.of_forall fun _ hh => (hij hh).elim
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ 1 := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  exact (hpos.and (hs.and (h.filter_mono nhdsWithin_le_nhds))).exists

lemma tube_open (n : ℕ) : IsOpen (tube n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change ∀ᶠ w in 𝓝 z, ∀ ⦃i j⦄, i < j → (w i).re < (w j).re
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i < j
  · have ho : IsOpen {w : Fin n → ℂ | (w i).re < (w j).re} :=
      isOpen_lt (Complex.continuous_re.comp (continuous_apply i))
        (Complex.continuous_re.comp (continuous_apply j))
    filter_upwards [ho.mem_nhds (x := z) (hz hij)] with _ h
    exact fun _ => h
  exact Eventually.of_forall fun _ hh => (hij hh).elim

lemma real_tube {t : Fin n → ℝ} : Newton.asComplex t ∈ tube n ↔ StrictMono t := by
  simp only [tube,Set.mem_ofPred_eq,Newton.asComplex,Complex.ofReal_re]

def gaps (δ : ℝ) (z : Fin (n+1) → ℂ) := offset δ (inc z)

lemma gaps_diff (δ : ℝ) : Differentiable ℂ (@gaps n δ) :=
  (offset_cont _).comp (differentiable_pi.mpr fun j =>
    (differentiable_apply j.succ).sub (differentiable_apply j.castSucc))

def admitted (z : Fin (n+1) → ℂ) (δ : ℝ) :=
  0 < δ ∧ δ ≤ 1 ∧ gaps δ z ∈ Newton.times (Fin n)

lemma admitted_quarter (hd : 0 < δ) (hu : δ ≤ 1) (h : Margin δ z) :
    admitted z (δ/4) := by
  refine ⟨by positivity,by linarith,offset_inside.mpr fun j => ?_⟩
  rw [inc,Complex.sub_re]
  linarith [h j.castSucc j.succ Fin.castSucc_lt_succ]

lemma exists_admitted (hz : z ∈ tube (n+1)) : ∃ δ, admitted z δ := by
  obtain ⟨δ,hd,hu,h⟩ := margin_exists hz
  exact ⟨_,admitted_quarter hd hu h⟩

def localValue (A : Schwinger r) (i : Fin (n+1) → Index r) (δ : ℝ)
    (x : Events (n+1)) (z : Fin (n+1) → ℂ) :=
  branch A i (Gaps.all n) δ x (gaps δ z)

def combined (A : Schwinger r) (i : Fin (n+1) → Index r) (x : Events (n+1))
    (z : Fin (n+1) → ℂ) :=
  if h : ∃ δ, admitted z δ then localValue A i h.choose x z else 0

theorem combined_eq (H : OrderedDensity S A) (et : E1a S) (h : Branches A i (Gaps.all n))
    (x : Events (n+1)) (hd : admitted z δ) :
    combined A i x z = localValue A i δ x z := by
  have hh : ∃ d, admitted z d := ⟨_,hd⟩
  rw [combined,dite_eq_left hh]
  have hc := hh.choose_spec
  rcases le_total hh.choose δ with he|he
  · exact transition H et h x hc.1 he hd.2.1 hd.2.2
  exact (transition H et h x hd.1 he hc.2.1 hc.2.2).symm

end Chronos

end TensorOS
