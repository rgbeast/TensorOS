module

public import TensorOS.EnergyThreshold

@[expose] public section

/-!
# The gap endpoint does not depend on the Euclidean time spacing

This result precedes reconstruction. No growth hypothesis or cluster
assumption is needed. Rounding the time down to a multiple of the old
spacing costs a constant, which the log-convexity lemma removes.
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
open ComponentData (Kernels WightmanAxioms)
open JointVacuum (Model)
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ}
variable {B : Kernels r}
open scoped ENNReal

namespace Threshold

lemma antitone (h : Basic S) (a : Packet r) (hs : 0 ≤ s) (ht : s ≤ t) :
    (connected S t a a).re ≤ (connected S s a a).re := by
  rcases ht.eq_or_lt with rfl|ht
  · exact le_rfl
  have he := decreases h (sub_pos.mpr ht) (a.later (s/2) (by positivity))
  rw [connected_shift h.invariance.translation _ _ (sub_pos.mpr ht).le,
    connected_shift h.invariance.translation _ _ le_rfl,
    add_halves,zero_add,sub_add_cancel] at he
  exact he

lemma floor_cost (hs : 0 < s) (ht : 0 < t) (hm : 0 < μ) (k : ℕ) :
    ∃ m : ℕ, (m:ℝ)*s ≤ (k:ℝ)*t ∧ Real.exp (-(s*μ))^m ≤
      Real.exp (-(t*μ))^k * Real.exp (s*μ) := by
  let x := (k:ℝ)*t/s
  have hx : 0 ≤ x := by unfold x; positivity
  refine ⟨⌊x⌋₊,(le_div_iff₀ hs).mp (Nat.floor_le hx),?_⟩
  have ha := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one x)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_lt_mul_of_pos_right ha hm]

theorem regrid (h : Basic S) (hs : 0 < s) (ht : 0 < t) (hm : 0 < μ)
    (g : GridGap S s μ) : GridGap S t μ := by
  apply (gridTail_iff h.normalized h.invariance.translation h.positive ht μ).mp
  intro a _
  let d := (connected S 0 a a).re
  have hd : 0 ≤ d := by
    unfold d
    rw [← E2.fluctuation_norm h.positive h.normalized]
    exact sq_nonneg _
  have hh := (gridGap_iff h.positive hs μ).mp g
  refine ⟨Real.exp (s*μ) * d,0,fun k _ => ?_⟩
  obtain ⟨m,ha,hb⟩ := floor_cost hs ht hm k
  rw [pow_zero,mul_one,div_le_iff₀' (by positivity),← mul_assoc]
  exact (antitone h a (by positivity) ha).trans
    ((hh.iterate h.invariance.translation hs a m).trans (mul_le_mul_of_nonneg_right hb hd))

theorem independent (h : Basic S) (hs : 0 < s) (ht : 0 < t) : energy S s = energy S t := by
  have hu {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : energy S x ≤ energy S y :=
    le_of_thresholds fun μ hm g =>
      (energy_iff h hy μ).mp (regrid h hx hy hm ((energy_iff h hx μ).mpr g))
  exact le_antisymm (hu hs ht) (hu ht hs)

end Threshold

end TensorOS
