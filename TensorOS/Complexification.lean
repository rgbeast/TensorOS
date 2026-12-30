module

public import TensorOS.CrossAxes

@[expose] public section

/-!
# Complexification of real data with uniformly bounded coordinate extensions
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

lemma ratio (hw : ‖w‖ < R/256) (i : ι) : ‖w i / (R:ℂ)‖ < 1/4 := by
  have hr : 0 < R := by linarith [norm_nonneg w]
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_lt_iff₀ hr]
  linarith [norm_le_pi_norm w i]

theorem Stage.insert (h : Stage f s F R C) (a : Axes f L B) (hc : B ≤ C)
    (hr : 2*R ≤ L) (hi : i ∉ s) :
    Stage f (insert i s) (fun x w => prolong (grid F R i x) w (w i / R)) (R/256) (14*C) := by
  have hp := a.positive.trans hc
  constructor
  · intro x hx
    exact (h.data a hc hr hx i).diff hp isOpen_ball differentiableOn_id
      (by simp only [div_eq_mul_inv]; exact (differentiable_apply i).differentiableOn.mul_const _)
      (fun w hw => mem_ball_zero_iff.mp hw) (fun w hw => (ratio (mem_ball_zero_iff.mp hw) i).le)
  · intro x hx w hw
    exact (h.data a hc hr hx i).bound hp hw (ratio hw i).le
  intro x hx u hu
  have hR : 0 < R := by linarith [norm_nonneg u]
  obtain ⟨g,hg,_,he,ht⟩ := h.slice a hc hr hx i (u := u) (by linarith)
  have hh : ‖asComplex u‖ < R/256 := by rwa [complex_norm]
  have hi' : |u i/R| < 1 := by
    have hi' := (ratio hh i).trans (by norm_num : (1:ℝ)/4 < 1)
    rwa [asComplex,← Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs] at hi'
  rw [(h.data a hc hr hx i).real hp hh hg he (ratio hh i),asComplex,← Complex.ofReal_div,
    ht _ hi',mul_div_cancel₀ _ hR.ne',keep_insert hi,add_assoc]

theorem Axes.stages (a : Axes f L B) (s : Finset ι) :
    ∃ (F : (ι → ℝ) → (ι → ℂ) → ℂ) (R C : ℝ), 0 < R ∧ 2*R ≤ L ∧ B ≤ C ∧ Stage f s F R C := by
  have hl := a.radius
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun x _ => f x,L/2,B,by positivity,by linarith,le_rfl,
      fun _ _ => differentiableOn_const _,fun x hx _ _ => a.bounded x (by linarith),?_⟩
    intro x _ u _
    simp [show keep ∅ u = 0 by ext; simp [keep]]
  | insert i s hi ih =>
    obtain ⟨F,R,C,hR,hr,hc,h⟩ := ih
    exact ⟨_,_,_,by positivity,by linarith,by linarith [a.positive],h.insert a hc hr hi⟩

theorem Axes.extension (a : Axes f L B) :
    ∃ (H : (ι → ℂ) → ℂ) (R : ℝ), 0 < R ∧ DifferentiableOn ℂ H (ball 0 R) ∧
      ∀ u : ι → ℝ, ‖u‖ < R → H (asComplex u) = f u := by
  obtain ⟨F,R,C,hR,_,_,h⟩ := a.stages Finset.univ
  have hz : ‖(0 : ι → ℝ)‖ < R := by simpa
  refine ⟨F 0,R,hR,h.holomorphic 0 hz,fun u hu => ?_⟩
  rw [h.real _ hz u hu,zero_add,show keep Finset.univ u = u by ext; simp [keep]]

end Cross

end TensorOS
