module

public import TensorOS.WickPairings

@[expose] public section

/-!
# Recovery of the Wick moment by mixed forward differences
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Gaussian

open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def polynomial (d : ℕ) (x : ℝ) := ∑ j ∈ range d, x^j / j.factorial

lemma remainder (q : ℝ) (n d : ℕ) (h : n < 2*d) :
    Tendsto (fun t : ℝ => (Real.exp (t^2*q) - polynomial d (t^2*q)) / t^n)
      (𝓝[>] 0) (𝓝 0) := by
  let K := (d.succ : ℝ) / ((d.factorial:ℝ)*d)
  have hx : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun t : ℝ => t^2*q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using
      (hx.pow 2).mul_const q
  have hl : Tendsto (fun t : ℝ => t^(2*d-n) * |q|^d * K) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (show 2*d-n ≠ 0 by omega),zero_mul] using
      (hx.pow
        (2*d-n) |>.mul_const (|q|^d)).mul_const K
  apply squeeze_zero_norm' _ hl
  filter_upwards [self_mem_nhdsWithin,hh.abs.eventually
    (ge_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with t (ht : 0 < t) he
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos ht,div_le_iff₀ (by positivity)]
  refine (Real.exp_bound he (by omega : 0 < d)).trans_eq ?_
  rw [abs_mul,abs_pow,abs_of_pos ht,mul_pow,← pow_mul,
    show t^(2*d) = t^(2*d-n)*t^n by rw [← pow_add,Nat.sub_add_cancel h.le]]
  unfold K
  ring

def stencil (C : I → I → ℝ) (t : ℝ) :=
  (∑ m, sign m * Real.exp (t^2 * quadratic C m)) / t^(Fintype.card I)

lemma polynomial_part (C : I → I → ℝ) (t : ℝ) (ht : 0 < t) :
    (∑ m, sign m * polynomial (Fintype.card I/2+1) (t^2 * quadratic C m)) /
      t^(Fintype.card I) = moment C := by
  let n := Fintype.card I
  have he (j : ℕ) : (∑ m, sign m * ((t^2 * quadratic C m)^j / j.factorial)) =
      t^(2*j) * (difference C j / j.factorial) := by
    simp only [difference,Finset.sum_div,mul_sum]
    exact sum_congr rfl fun m _ => by rw [mul_pow,pow_mul]; ring
  simp only [polynomial,mul_sum]
  rw [sum_comm]
  simp only [he]
  rw [sum_range_succ]
  have hz : (∑ j ∈ range (n/2),t^(2*j) * (difference C j / j.factorial)) = 0 := by
    apply sum_eq_zero
    intro j hj
    have h : j < n/2 := mem_range.mp hj
    rw [cancels_below C (show 2*j < n by omega),zero_div,mul_zero]
  rw [hz,zero_add]
  by_cases h : 2*(n/2) = n
  · rw [moment_even C h,h]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne')
  rw [cancels_below C (show 2*(n/2) < n by omega),zero_div,mul_zero,zero_div]
  exact (ite_eq_right h).symm

lemma stencil_limit (C : I → I → ℝ) :
    Tendsto (stencil C) (𝓝[>] 0) (𝓝 (moment C)) := by
  let n := Fintype.card I
  let d := n/2+1
  let err m (t : ℝ) :=
    (Real.exp (t^2 * quadratic C m) - polynomial d (t^2 * quadratic C m)) / t^n
  have he (m : I → Bool) : Tendsto (fun t => sign m * err m t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (remainder (quadratic C m) n d (by unfold d; omega)).const_mul (sign m)
  have hh : Tendsto (fun t => ∑ m, sign m * err m t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun m _ => he m)
  have hl := hh.add_const (moment C)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [err,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,sub_div]
  rw [polynomial_part C t ht,sub_add_cancel]
  rfl

end TensorOS.Gaussian
