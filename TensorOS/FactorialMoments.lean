module

public import TensorOS.MomentGrowth
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section

/-!
# Positive Hankel matrices with factorial growth

Vandermonde's identity makes the factorial Hankel kernel a locally
finite sum of rank-one positive kernels. Restricting the indices to
multiples of three gives the example used in the shell comparison.
-/

noncomputable section
open Set Filter Topology
open TensorWightman.QFT.Reconstruction (MatrixPositive)
namespace TensorOS.Moment

def row (k i : ℕ) : ℝ := i.factorial * (i.choose k : ℝ)

lemma row_sum (i j N : ℕ) (hN : j < N) :
    ∑ k ∈ Finset.range N, row k i * row k j = ((i+j).factorial : ℝ) := by
  have hc : (i+j).choose j = ∑ k ∈ Finset.range (j+1), i.choose k * j.choose k := by
    rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk)]
  rw [← Nat.add_choose_mul_factorial_mul_factorial,hc]
  push_cast
  rw [← Finset.sum_subset (Finset.range_mono hN)
    (f := fun k => row k i * row k j) (fun k _ hk => by
      have h : j < k := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hk))
      simp [row,Nat.choose_eq_zero_of_lt h])]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by unfold row; ring

theorem factorial_positive (d : ℕ) : Hankel (fun n => (d*n).factorial) := by
  let K (k i j : ℕ) := row k (d*i) * row k (d*j)
  intro α s a c
  refine MatrixPositive.limit (L := atTop)
    (K := fun i j => (((d*(i+j)).factorial : ℝ) : ℂ))
    (B := fun N i j => (↑(∑ k ∈ Finset.range N, K k i j) : ℂ)) ?_ ?_ s a c
  · filter_upwards with N
    exact sum_positive _ K fun k => product_positive (fun i => row k (d*i))
  intro i j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (d*j)] with N hN
  simp only [K,row_sum _ _ _ hN,mul_add]

def triple (n : ℕ) : ℝ := (3*n).factorial

theorem triple_basic : Basic (hierarchy triple) :=
  basic (factorial_positive 3) (by norm_num [triple])

theorem triple_growth : OriginalGrowth (hierarchy triple) := by
  apply (power_iff triple_basic).mpr
  refine ⟨6^3,3,by norm_num,?_⟩
  intro n _
  rw [triple,abs_of_nonneg (by positivity)]
  apply (show ((3*(n+n)).factorial : ℝ) ≤ ((3*(n+n):ℕ):ℝ)^(3*(n+n)) by
    exact_mod_cast Nat.factorial_le_pow (3*(n+n))).trans_eq
  rw [pow_mul,← mul_pow]
  push_cast
  ring

/-- Even unit separation cannot compensate the extra factorial. -/
theorem triple_large (C : ℝ) (hC : 1 ≤ C) :
    ∃ n : ℕ, 0 < n ∧ C^n * (n.factorial : ℝ)^2 * 2 < triple n := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  have h : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  have hc : 0 < C := by linarith
  have hp : C^n * 2 < ((↑(n+n+1 : ℕ)) : ℝ)^n := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) h.ne') (by positivity))
    rw [← mul_pow]
    exact pow_lt_pow_left₀ (by push_cast; linarith) (by positivity) h.ne'
  have hm : n.factorial * n.factorial ≤ (n+n).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n n)
  have hb : n.factorial^2 * (n+n+1)^n ≤ (3*n).factorial := by
    rw [sq,show 3*n = (n+n)+n by omega]
    exact (Nat.mul_le_mul_right _ hm).trans Nat.factorial_mul_pow_le_factorial
  refine ⟨n,h,?_⟩
  rw [mul_right_comm]
  apply (mul_lt_mul_of_pos_right hp (by positivity : 0 < (n.factorial : ℝ)^2)).trans_le
  rw [mul_comm,triple]
  exact_mod_cast hb

end TensorOS.Moment
