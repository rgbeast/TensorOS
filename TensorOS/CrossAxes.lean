module

public import TensorOS.CrossStep

@[expose] public section

/-!
# Uniform real coordinate slices and finite stages of complexification
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Cross
open Metric
open Complex (I)
variable {C R B L : ℝ} {z : ℂ}
variable {ι : Type} [Fintype ι] {x : ι → ℝ} {w : ι → ℂ}
open Newton (asComplex disk)
open scoped Classical
variable {f : (ι → ℝ) → ℂ} {i : ι} {s : Finset ι} {F : (ι → ℝ) → (ι → ℂ) → ℂ}

def axis (i : ι) (t : ℝ) (j : ι) := if j = i then t else 0
def keep (s : Finset ι) (x : ι → ℝ) (j : ι) := if j ∈ s then x j else 0

lemma axis_bound (i : ι) (t : ℝ) : ‖axis i t‖ ≤ |t| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro j
  by_cases h : j = i <;> simp [axis,h]

lemma keep_bound (s : Finset ι) (u : ι → ℝ) : ‖keep s u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  by_cases h : j ∈ s
  · simpa [keep,h] using norm_le_pi_norm u j
  simp [keep,h]

omit [Fintype ι] in
lemma keep_insert (hi : i ∉ s) (u : ι → ℝ) :
    keep (insert i s) u = keep s u + axis i (u i) := by
  funext j
  by_cases h : j = i <;> simp [keep,axis,h,hi]

structure Axes (f : (ι → ℝ) → ℂ) (L B : ℝ) : Prop where
  radius : 0 < L
  positive : 0 ≤ B
  bounded : ∀ x, ‖x‖ < L → ‖f x‖ ≤ B
  line : ∀ x, ‖x‖ < L → ∀ i, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 L) ∧
    (∀ z ∈ ball (0:ℂ) L, ‖g z‖ ≤ B) ∧ ∀ t : ℝ, |t| < L → g t = f (x + axis i t)

structure Stage (f : (ι → ℝ) → ℂ) (s : Finset ι) (F : (ι → ℝ) → (ι → ℂ) → ℂ) (R C : ℝ) :
    Prop where
  holomorphic : ∀ x, ‖x‖ < R → DifferentiableOn ℂ (F x) (ball 0 R)
  bounded : ∀ x, ‖x‖ < R → ∀ z, ‖z‖ < R → ‖F x z‖ ≤ C
  real : ∀ x, ‖x‖ < R → ∀ u, ‖u‖ < R → F x (asComplex u) = f (x + keep s u)

def grid (F : (ι → ℝ) → (ι → ℂ) → ℂ) (R : ℝ) (i : ι) (x : ι → ℝ)
    (w : ι → ℂ) (j : ℕ) := F (x + axis i (R*Hardy.node j)) w

lemma shift (hx : ‖x‖ < R/256) (i : ι) (j : ℕ) :
    ‖x + axis i (R*Hardy.node j)‖ < R := by
  have hr : 0 < R := by linarith [norm_nonneg x]
  apply (norm_add_le _ _).trans_lt
  have hh := axis_bound i (R * Hardy.node j)
  rw [abs_mul,abs_of_pos hr,abs_of_nonneg (Hardy.node_mem j).1] at hh
  nlinarith [(Hardy.node_mem j).2]

lemma Stage.slice (h : Stage f s F R C) (a : Axes f L B) (hc : B ≤ C) (hr : 2*R ≤ L)
    (hx : ‖x‖ < R/256) (i : ι) {u : ι → ℝ} (hu : ‖u‖ < R) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ (∀ z ∈ disk, ‖g z‖ ≤ C) ∧
      grid F R i x (asComplex u) = g ∘ Hardy.a ∧
      ∀ t : ℝ, |t| < 1 → g t = f (x + keep s u + axis i (R*t)) := by
  have hp : 0 < R := (norm_nonneg _).trans_lt hu
  have ht : ‖x+keep s u‖ < L := (norm_add_le _ _).trans_lt (by linarith [keep_bound s u])
  obtain ⟨g,hg,hb,he⟩ := a.line _ ht i
  have hm : MapsTo (fun z : ℂ => R*z) disk (ball 0 L) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    nlinarith [mem_ball_zero_iff.mp hz]
  have hk (t : ℝ) (ht : |t| < 1) :
      g ((R:ℂ)*(t:ℂ)) = f (x + keep s u + axis i (R*t)) := by
    rw [← Complex.ofReal_mul,he]
    rw [abs_mul,abs_of_pos hp]
    nlinarith
  refine ⟨_,hg.comp (differentiable_const _ |>.mul differentiable_id).differentiableOn hm,
    (fun _ hz => (hb _ (hm hz)).trans hc),?_,hk⟩
  funext j
  change F (x + axis i (R*Hardy.node j)) (asComplex u) = g ((R:ℂ)*(Hardy.node j:ℂ))
  rw [h.real _ (shift hx i j) u hu,hk _ (by
    rw [abs_of_nonneg (Hardy.node_mem j).1]; linarith [(Hardy.node_mem j).2]),add_right_comm]

lemma Stage.data (h : Stage f s F R C) (a : Axes f L B) (hc : B ≤ C) (hr : 2*R ≤ L)
    (hx : ‖x‖ < R/256) (i : ι) : BranchData (grid F R i x) R C := by
  refine ⟨fun j => h.holomorphic _ (shift hx i j),fun w hw j => h.bounded _ (shift hx i j) _ hw,?_⟩
  intro u hu
  obtain ⟨g,hg,hb,he,_⟩ := h.slice a hc hr hx i hu
  exact ⟨g,hg,hb,he⟩

end Cross

end TensorOS
