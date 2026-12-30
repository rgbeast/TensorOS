module

public import TensorOS.CrossCoefficients

@[expose] public section

/-!
# A bounded joint extension step with a prescribed real slice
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
open Hardy (a basis coeff)
variable {G : (ι → ℂ) → ℕ → ℂ}

theorem BranchData.bound (h : BranchData G R B) (hb : 0 ≤ B)
    (hw : ‖w‖ < R/256) (hz : ‖z‖ ≤ 1/4) : ‖prolong G w z‖ ≤ 14*B := by
  have hu := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/7)
    (by norm_num)).mul_left (4*B)
  have he := h.piece_le hb hw hz
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hu.summable
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum he hu.summable).trans ?_)
  rw [hu.tsum_eq]
  exact le_of_eq (by ring)

theorem BranchData.diff {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [ProperSpace X]
    {V : Set X} {p : X → ι → ℂ} {q : X → ℂ}
    (h : BranchData G R B) (hb : 0 ≤ B) (ho : IsOpen V)
    (hp : DifferentiableOn ℂ p V) (hq : DifferentiableOn ℂ q V)
    (hr : ∀ x ∈ V, ‖p x‖ < R/256) (ht : ∀ x ∈ V, ‖q x‖ ≤ 1/4) :
    DifferentiableOn ℂ (fun x => prolong G (p x) (q x)) V := by
  let F (m : ℕ) (x : X) := piece G (p x) (q x) m
  have hu := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/7)
    (by norm_num)).mul_left (4*B)
  have hl := tendstoUniformlyOn_tsum (f := F) (s := V) hu
    (fun m x hx => h.piece_le hb (hr x hx) (ht x hx) m)
  have hd (m : ℕ) : DifferentiableOn ℂ (F m) V := by
    have hm : MapsTo p V (ball 0 R) := by
      intro x hx
      rw [mem_ball_zero_iff]
      linarith [hr x hx,norm_nonneg (p x)]
    apply DifferentiableOn.mul _ ((h.coeff_diff m).comp hp hm)
    intro x hx
    exact (Newton.basis_diff m ((ht x hx).trans (by norm_num))).comp_differentiableWithinAt x
      (hq x hx)
  exact (NormalFamily.derivative_limit ho
    (fun s => DifferentiableOn.fun_sum fun j _ => hd j) hl.tendstoLocallyUniformlyOn).1

omit [Fintype ι] in
lemma node_values (G : (ι → ℂ) → ℕ → ℂ) (w : ι → ℂ) (k : ℕ) :
    prolong G w (a k) = G w k := by
  rw [prolong,tsum_eq_sum (s := Finset.range (k+1))]
  · exact Hardy.interpolate _ _
  intro m hm
  rw [piece,Hardy.basis_zero (by simp at hm; omega : k < m),zero_mul]

lemma determine {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 (1/4)))
    (hh : DifferentiableOn ℂ h disk) (he : ∀ k, g (a k) = h (a k)) :
    EqOn g h (ball 0 (1/4)) := by
  have hi : Injective a := by
    intro j k e
    rcases lt_trichotomy j k with h|h|h
    · exact (Hardy.a_ne h e.symm).elim
    · exact h
    · exact (Hardy.a_ne h e).elim
  have hs : Set.range a ⊆ closedBall (0:ℂ) (1/8) := by
    rintro _ ⟨k,rfl⟩
    exact mem_closedBall_zero_iff.mpr (Hardy.norm_a k)
  obtain ⟨w,hw,ha⟩ := (Set.infinite_range_of_injective hi).exists_accPt_of_subset_isCompact
    (isCompact_closedBall _ _) hs
  have hm : w ∈ ball (0:ℂ) (1/4) := closedBall_subset_ball (by norm_num) hw
  refine (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    ((hh.mono (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1))).analyticOnNhd isOpen_ball)
    (convex_ball _ _).isPreconnected hm ?_
  apply (accPt_iff_frequently_nhdsNE.mp ha).mono
  rintro _ ⟨j,rfl⟩
  exact he j

theorem BranchData.real (h : BranchData G R B) (hb : 0 ≤ B) (hw : ‖w‖ < R/256)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disk) (he : G w = g ∘ a)
    (hz : ‖z‖ < 1/4) : prolong G w z = g z := by
  have hd : DifferentiableOn ℂ (prolong G w) (ball 0 (1/4)) :=
    h.diff hb isOpen_ball (differentiableOn_const w) differentiableOn_id
      (fun _ _ => hw) (fun _ hx => (mem_ball_zero_iff.mp hx).le)
  exact determine hd hg (fun k => by rw [node_values,he]; rfl) (mem_ball_zero_iff.mpr hz)

end Cross

end TensorOS
