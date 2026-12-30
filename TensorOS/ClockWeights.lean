module

public import TensorOS.ClockVacuum

@[expose] public section

/-!
# Bounds for the reflected diagonal and for clocks with the first insertion fixed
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
namespace PositiveClock
open Complex (I)
open Metric
open Newton (disk asComplex)
open Sites
variable {n m : ℕ} {z : Fin n → ℂ} {w : Fin m → ℂ}
open JointVacuum (join_order)
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {i : Fin n → Index r} {j : Fin m → Index r} {x : Events n} {y : Events m}
open Chronos
variable {δ : ℝ}

lemma join_bound {X : Type} [NormedAddCommGroup X] {a : Fin n → X} {b : Fin m → X}
    {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖joined a b‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ha)).mpr
  intro i
  cases i using Fin.addCases with
  | left j =>
    rw [joined,join_order,Fin.append_left]
    exact (norm_le_pi_norm a j.rev).trans ha
  | right j =>
    rw [joined,join_order,Fin.append_right]
    exact (norm_le_pi_norm _ _).trans hb

lemma pair_weight (δ : ℝ) (x : Events n) (z : Fin n → ℂ) :
    weight δ (joined x x) (pair (conj ∘ z) z) ≤ weight δ x z := by
  have he : ‖-(conj ∘ z)‖ ≤ ‖z‖ := by
    rw [norm_neg]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    simpa using norm_le_pi_norm z k
  exact add_le_add_left (add_le_add (add_le_add_right (join_bound le_rfl le_rfl) _)
    (join_bound he le_rfl)) _

lemma pair_margin (ha : ∀ j, δ ≤ (z j).re) (h : Margin δ z) (hd : 0 < δ) :
    Margin δ (pair (conj ∘ z) z) := by
  intro a b hab
  cases a using Fin.addCases with
  | left j =>
    cases b using Fin.addCases with
    | left k =>
      simp only [pair,joined,join_order,Fin.append_left,Pi.neg_apply,
        Function.comp_apply,Complex.neg_re,Complex.conj_re]
      have hh : k.rev < j.rev := by simpa using (show j < k from hab)
      linarith [h _ _ hh]
    | right k =>
      simp only [pair,joined,join_order,Fin.append_left,Fin.append_right,Pi.neg_apply,
        Function.comp_apply,Complex.neg_re,Complex.conj_re]
      linarith [ha j.rev,ha k]
  | right j =>
    cases b using Fin.addCases with
    | left k =>
      simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at hab
      omega
    | right k =>
      simp only [pair,joined,join_order,Fin.append_right]
      exact h j k (by simpa using hab)

def center (x : Events (n+1)) : Events (n+1) := fun k => spatial (x k + -x 0)

def anchor (z : Fin (n+1) → ℂ) := Chronos.move (1-z 0) z

lemma center_bound (x : Events (n+1)) : ‖center x‖ ≤ 2*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  refine (spatial_bound _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_neg,two_mul]
  exact add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)

lemma anchor_bound (z : Fin (n+1) → ℂ) : ‖anchor z‖ ≤ 1+2*‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  refine (norm_add_le (z k) (1-z 0)).trans ?_
  linarith [norm_sub_le (1:ℂ) (z 0),norm_one (α := ℂ),norm_le_pi_norm z 0,norm_le_pi_norm z k]

lemma anchor_weight (hd : 0 < δ) (x : Events (n+1)) (z : Fin (n+1) → ℂ) :
    weight δ (center x) (anchor z) ≤ 2*weight δ x z := by
  unfold weight
  linarith [center_bound x,anchor_bound z,inv_pos.mpr hd]

lemma anchor_margin {z : Fin (n+1) → ℂ} (h : Margin δ z) :
    Margin δ (anchor z) := by
  intro i j hij
  simp only [anchor,Chronos.move,Complex.add_re]
  linarith [h i j hij]

@[simp] lemma anchor_zero (z : Fin (n+1) → ℂ) : anchor z 0 = 1 := by
  unfold anchor Chronos.move
  ring

end PositiveClock

end TensorOS
