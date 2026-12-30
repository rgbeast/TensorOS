module

public import TensorOS.AxisAnalyticity

@[expose] public section

/-!
# From finitely many local holomorphic slices to a common radius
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

def Slice (f : (ι → ℝ) → ℂ) (i : ι) :=
  ∃ H : (ι → ℝ) → ℂ → ℂ, ContinuousAt (uncurry H) (0,0) ∧
    (∀ᶠ p : (ι → ℝ) × ℂ in 𝓝 (0,0), DifferentiableAt ℂ (H p.1) p.2) ∧
      ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 (0,0), H p.1 p.2 = f (p.1 + axis i p.2)

lemma uniform_radius {Y : Type} [NormedAddCommGroup Y]
    {P : (ι → ℝ) × Y → Prop} (h : ∀ᶠ p in 𝓝 ((0:ι → ℝ),(0:Y)), P p) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ι → ℝ, ‖x‖ < L → ∀ y : Y, ‖y‖ < L → P (x,y) := by
  obtain ⟨L,hL,hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨L,hL,fun x hx y hy => hh ?_⟩
  rw [show ((0 : ι → ℝ),(0:Y)) = 0 from rfl,mem_ball_zero_iff,Prod.norm_def]
  exact max_lt hx hy

lemma axes_of_slices (hc : ContinuousAt f 0) (hs : ∀ i, Slice f i) :
    ∃ L : ℝ, Axes f L (‖f 0‖+1) := by
  choose H hH hd he using hs
  let B := ‖f 0‖+1
  have hz (i : ι) : H i 0 0 = f 0 := by
    simpa [show axis i 0 = 0 by ext; simp [axis]] using (he i).self_of_nhds
  have ha : ∀ᶠ p : (ι → ℝ) × ℂ in 𝓝 (0,0),
      ∀ i, DifferentiableAt ℂ (H i p.1) p.2 ∧ ‖H i p.1 p.2‖ ≤ B := by
    apply eventually_all.mpr
    intro i
    have ht : ‖uncurry (H i) (0,0)‖ < B := by simp [uncurry,hz,B]
    exact (hd i).and (((hH i).norm.eventually (gt_mem_nhds ht)).mono fun _ h => h.le)
  have ht : ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 (0,0),
      ‖f p.1‖ < B ∧ ∀ i, H i p.1 p.2 = f (p.1 + axis i p.2) :=
    ((hc.norm.comp (f := fun p : (ι → ℝ) × ℝ => p.1) (x := (0,0)) continuousAt_fst).eventually (gt_mem_nhds (lt_add_one _))).and
      (eventually_all.mpr he)
  obtain ⟨R,hR,hr⟩ := uniform_radius ha
  obtain ⟨S,hS,hs⟩ := uniform_radius ht
  let L := min R S
  have hl := lt_min hR hS
  refine ⟨L,hl,by positivity,?_,?_⟩
  · intro x hx
    exact (hs x (lt_min_iff.mp hx).2 0 (by simpa)).1.le
  intro x hx i
  have hh := hr x (lt_min_iff.mp hx).1
  refine ⟨H i x,fun z hz => (hh z ((lt_min_iff.mp (mem_ball_zero_iff.mp hz)).1) i).1.differentiableWithinAt,
    fun z hz => (hh z ((lt_min_iff.mp (mem_ball_zero_iff.mp hz)).1) i).2,?_⟩
  exact fun t ht => (hs x (lt_min_iff.mp hx).2 t (lt_min_iff.mp ht).2).2 i

end Cross

end TensorOS
