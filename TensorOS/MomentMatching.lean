module

public import TensorOS.MomentKernels
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Positive moment sequences with identical finite truncations

Fix an arbitrary order N. Match the first N+1 fast moments by signed
interpolation on N+1 nodes. Adding a positive correction to both sides
makes two positive Hankel kernels with the same nonzero normalization.
Only one has an exponential majorant.
-/

noncomputable section
open Set Filter Topology
open scoped Real ComplexConjugate
open TensorWightman.QFT.Reconstruction (MatrixPositive)

namespace TensorOS.Moment

open Matrix

def node {N : ℕ} (j : Fin N) : ℝ := j.val

lemma interpolate (N : ℕ) (m : ℕ → ℝ) :
    ∃ d : Fin (N+1) → ℝ, ∀ n ≤ N, atoms node d n = m n := by
  let V := vandermonde (node (N := N+1))
  have hu : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) hij)
  obtain ⟨d,hd⟩ := vecMul_surjective_iff_isUnit.mpr hu (fun j => m j.val)
  exact ⟨d,fun n hn => congrFun hd ⟨n,Nat.lt_succ_of_le hn⟩⟩

lemma atoms_nonneg {N : ℕ} (d : Fin N → ℝ) (hd : ∀ j, 0 ≤ d j) (n : ℕ) :
    0 ≤ atoms node d n := by
  apply Finset.sum_nonneg
  exact fun j _ => mul_nonneg (hd j) (pow_nonneg (Nat.cast_nonneg _) _)

lemma atoms_bound {N : ℕ} (d : Fin N → ℝ) (hd : ∀ j, 0 ≤ d j) (n : ℕ) :
    atoms node d n ≤ atoms node d 0 * (N : ℝ)^n := by
  unfold atoms
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [pow_zero,mul_one]
  apply mul_le_mul_of_nonneg_left _ (hd j)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr j.isLt.le) _

lemma atoms_add {N : ℕ} (d e : Fin N → ℝ) (n : ℕ) :
    atoms node (fun j => d j + e j) n = atoms node d n + atoms node e n := by
  simp only [atoms, add_mul, Finset.sum_add_distrib]

/-- All orders through N agree, including the vacuum value. -/
theorem match_prefix (N : ℕ) :
    ∃ m r : ℕ → ℝ, Hankel m ∧ Hankel r ∧ m 0 = 1 ∧ r 0 = 1 ∧
      (∀ n ≤ N, m n = r n) ∧
      (∀ n, 0 ≤ m n ∧ m n ≤ ((N+1:ℕ) : ℝ)^n) ∧
      ∃ z : ℝ, 0 < z ∧ ∀ n, fast n ≤ z * r n := by
  obtain ⟨d,hd⟩ := interpolate N fast
  let e := fun j => |d j|
  let p := fun j => d j + e j
  have he : ∀ j, 0 ≤ e j := fun _ => abs_nonneg _
  have hp : ∀ j, 0 ≤ p j := fun j => by
    unfold p e
    linarith [neg_le_abs (d j)]
  let u := atoms node p
  let v := fun n => fast n + atoms node e n
  have huv : ∀ n ≤ N, u n = v n := by
    intro n hn
    unfold u p v
    rw [atoms_add, hd n hn]
  have hz : 0 < u 0 := by
    rw [huv 0 (Nat.zero_le _)]
    unfold v
    rw [fast_zero]
    exact add_pos_of_pos_of_nonneg one_pos (atoms_nonneg e he 0)
  refine ⟨fun n => u n / u 0, fun n => v n / u 0,
    Hankel.div (m := u) (atoms_positive node p hp) hz,
    Hankel.div (m := v) (Hankel.add fast_positive (atoms_positive node e he)) hz,
    div_self hz.ne', ?_, fun n hn => congrArg (· / u 0) (huv n hn), ?_, u 0, hz, ?_⟩
  · change v 0 / u 0 = 1
    rw [← huv 0 (Nat.zero_le _), div_self hz.ne']
  · intro n
    refine ⟨div_nonneg (atoms_nonneg p hp n) hz.le, (div_le_iff₀ hz).mpr ?_⟩
    rw [mul_comm]
    exact atoms_bound p hp n
  · intro n
    rw [mul_div_cancel₀ _ hz.ne']
    exact le_add_of_nonneg_right (atoms_nonneg e he n)

end TensorOS.Moment
