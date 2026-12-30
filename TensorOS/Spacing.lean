module

public import TensorOS.EuclideanTests
public import TensorWightman.FlatSupport

@[expose] public section

/-!
# The minimum pair separation and flat test functions

A cutoff at one treats arities zero and one with no exceptional
definition. The metric on event tuples is the supremum metric.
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
variable {n : ℕ} {x : Events n} {δ : ℝ}

def clear (n : ℕ) := {x : Events n | Injective x}

lemma clear_open (n : ℕ) : IsOpen (clear n) := by
  have h : clear n = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : Events n | x i ≠ x j} := by
    ext x
    simp only [mem_iInter,mem_ofPred_eq,clear]
    exact ⟨fun hx _ _ hij => hx.ne hij,fun h _ _ he => by_contra fun hn => h _ _ hn he⟩
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl

structure Spacing (x : Events n) (δ : ℝ) : Prop where
  pos : 0 < δ
  le_one : δ ≤ 1
  pair : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖

lemma Spacing.clear (h : Spacing x δ) : Injective x := by
  intro i j he
  by_contra hn
  have := h.pos.trans_le (h.pair i j hn)
  simp [he] at this

lemma collision (x : Events n) {i j : Fin n} (h : i ≠ j) :
    ∃ y ∈ diagonals n, dist x y ≤ ‖x i - x j‖ := by
  let y := Function.update x i (x j)
  refine ⟨y,⟨i,j,h,by simp [y,h.symm]⟩,?_⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  by_cases hk : k = i
  · simp [y,hk]
  simp [y,hk]

lemma pick (hx : Injective x) :
    ∃ δ, Spacing x δ ∧ (δ = 1 ∨ ∃ y ∈ diagonals n, dist x y ≤ δ) := by
  let d (p : Fin n × Fin n) := if p.1 = p.2 then (1:ℝ) else ‖x p.1 - x p.2‖
  let s := insert 1 (Finset.univ.image d)
  have h : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let δ := s.min' h
  have hm : δ ∈ s := Finset.min'_mem _ _
  have hp (r) (hr : r ∈ s) : 0 < r := by
    rcases Finset.mem_insert.mp hr with rfl|he
    · exact one_pos
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
    dsimp only [d]
    split
    · exact one_pos
    next hn => exact norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hn))
  refine ⟨δ,⟨hp _ hm,Finset.min'_le _ _ (Finset.mem_insert_self _ _),fun i j hij => ?_⟩,?_⟩
  · have he : d (i,j) ∈ s := Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem d (Finset.mem_univ _))
    simpa [d,hij] using! (show δ ≤ d (i,j) from Finset.min'_le _ _ he)
  rcases Finset.mem_insert.mp hm with h|he
  · exact Or.inl h
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.mem_image.mp he
  rw [← h]
  by_cases hij : i = j
  · exact Or.inl (by simp [d,hij])
  exact Or.inr (by simpa [d,hij] using! collision x hij)

lemma flat_value (f : ZeroTest n) {y : Events n} (hy : y ∈ diagonals n) : f.val y = 0 := by
  have h := congrArg norm (f.property 0 y hy)
  rwa [norm_iteratedFDeriv_zero,norm_zero,norm_eq_zero] at h

lemma flat_bound (f : Test n) (g : ZeroTest n) {u : Events n}
    (hf : ∀ z, f z = g.val (z+u)) (hx : Spacing (x+u) δ)
    (hm : δ = 1 ∨ ∃ y ∈ diagonals n, dist (x+u) y ≤ δ) (N : ℕ) :
    ‖f x‖ ≤ Carriers.bound f 0 N * δ^N := by
  rcases hm with rfl|⟨y,hy,hd⟩
  · simpa only [one_pow,pow_zero,one_mul,mul_one,norm_iteratedFDeriv_zero] using!
      Carriers.bounded f 0 N 0 (Nat.zero_le _) x
  have hb : Carriers.FlatOn {z | z + u ∈ diagonals n} f := by
    intro k z hz
    rw [show ⇑f = (fun z => g.val (z+u)) from funext hf,iteratedFDeriv_comp_add_right]
    exact g.property _ _ hz
  have ha : y-u ∈ {z | z+u ∈ diagonals n} := by simpa using hy
  have hl : dist x (y-u) ≤ δ := by rwa [← dist_add_right x (y-u) u,sub_add_cancel]
  simpa only [norm_iteratedFDeriv_zero] using!
    hb.bound_jet ha hx.pos.le N N 0 (by omega) x hl

end Separated

end TensorOS
