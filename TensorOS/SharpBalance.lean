module

public import TensorOS.PolynomialLoss

@[expose] public section

/-!
# An exponential weight for residual marks

At least one child of every reflection cut loses a mark. The other
child cannot gain any. Charging the interpolation loss to 2^k rather
than k contracts that loss by at least a factor 3/4 per level. This
makes the slope of the depth in log M independent of the arity.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Balance.Sharp
open Real
variable {A b T : ℝ} {k n d i j : ℕ}

def charge (A b T : ℝ) (d n k : ℕ) :=
  n * cost A b n d + k + (2:ℝ)^k * exp (-(d:ℝ)/4) * T

lemma smaller (hi : i < k) (hj : j ≤ k) :
    (2:ℝ)^i + 2^j ≤ 2^k * (3/2) := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+1 ≤ k from hi)
  rw [pow_succ] at h
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj]

lemma contract (hi : i+j+2 = 2*k) (hl : i ≤ k) (hr : j ≤ k) :
    (2:ℝ)^i + 2^j ≤ 2*2^k * exp (-1/4) := by
  have he : (2:ℝ)^i + 2^j ≤ 2^k*(3/2) := by
    by_cases h : i < k
    · exact smaller h hr
    rw [add_comm]
    exact smaller (by omega) hl
  apply he.trans
  have hp := Real.add_one_le_exp (-1/4)
  nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 2^k)]

lemma exp_drop (ht : 0 ≤ T) (hi : i+j+2 = 2*k) (hl : i ≤ k) (hr : j ≤ k) :
    (2:ℝ)^i * exp (-(d:ℝ)/4) * T + 2^j * exp (-(d:ℝ)/4) * T ≤
      2 * (2^k * exp (-((d:ℝ)+1)/4) * T) := by
  rw [show -((d:ℝ)+1)/4 = -1/4 + -(d:ℝ)/4 by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_right (contract hi hl hr)
    (show 0 ≤ exp (-(d:ℝ)/4)*T by positivity)]

lemma step {p q : ℕ} (hb : 0 ≤ b) (ht : 0 ≤ T)
    (hp : 0 < p) (hq : 0 < q) (hn : p+q = 2*n) (hi : i+j+2 = 2*k)
    (hl : i ≤ k) (hr : j ≤ k) :
    2 + charge A b T d p i + charge A b T d q j ≤ 2 * charge A b T (d+1) n k := by
  have h₁ := mul_le_mul_of_nonneg_left
    (cost_le (A := A) (d := d) hb hp (show p ≤ 2*n by omega)) (Nat.cast_nonneg p)
  have h₂ := mul_le_mul_of_nonneg_left
    (cost_le (A := A) (d := d) hb hq (show q ≤ 2*n by omega)) (Nat.cast_nonneg q)
  have hn' : (p:ℝ)+q = 2*n := by exact_mod_cast hn
  have hi' : (i:ℝ)+j+2 = 2*k := by exact_mod_cast hi
  simp only [charge,Nat.cast_succ]
  linarith only [h₁,h₂,congrArg (· * cost A b n (d+1)) hn',hi',exp_drop (d := d) ht hi hl hr]

lemma seed (ht : 0 ≤ T) : n * (A+b*log n) + k*T ≤ charge A b T 0 n k := by
  simp only [charge,cost,Nat.cast_zero,add_zero,neg_zero,zero_div,exp_zero,mul_one]
  have hk : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  linarith [mul_le_mul_of_nonneg_right hk ht,Nat.cast_nonneg (α := ℝ) k]

theorem finite_bound {L : ℕ} {E : Class} (hs : Splits E)
    (hc : ∀ {n k x}, E n k x → n ≤ L → x ≤ exp (n * (A+b*log n) + k*T))
    (hb : 0 ≤ b) (ht : 0 ≤ T) (d : ℕ) {x : ℝ} (hx : E n k x) (hl : n*2^d ≤ L) :
    x ≤ exp (charge A b T d n k) := by
  induction d generalizing n k x with
  | zero => exact (hc hx (by simpa using hl)).trans (exp_le_exp.mpr (seed ht))
  | succ d ih =>
    by_cases hk0 : k = 0
    · subst k
      have hn : n ≤ L := le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(d+1))) hl
      apply (hc hx hn).trans
      simp only [charge,cost,Nat.cast_zero,zero_mul,add_zero,exp_le_exp]
      apply le_add_of_le_of_nonneg _ (by positivity)
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨p,q,i,j,u,v,hu,hv,hn,hi,hil,hjl,hb'⟩ := hs.cut hx (Nat.pos_of_ne_zero hk0)
    rw [pow_succ,← mul_assoc,mul_right_comm n] at hl
    have hp := le_trans (Nat.mul_le_mul_right (2^d) (show p ≤ n*2 by omega)) hl
    have hq := le_trans (Nat.mul_le_mul_right (2^d) (show q ≤ n*2 by omega)) hl
    have h4 : (4:ℝ) ≤ exp 2 := by linarith [show (2:ℝ)^2 ≤ exp 2 by simpa using Newton.two_pow 2]
    apply le_of_sq_le_sq _ (exp_pos _).le
    refine hb'.trans ((mul_le_mul
      (mul_le_mul h4 (ih hu hp) (hs.nonneg hu) (exp_pos _).le) (ih hv hq) (hs.nonneg hv)
        (by positivity)).trans ?_)
    rw [← exp_add,← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    exact step hb ht (hs.positive hu) (hs.positive hv) hn hi hil hjl

theorem induction_bound {E : Class} (hs : Splits E)
    (hc : ∀ {n k x}, E n k x → x ≤ exp (n * (A+b*log n) + k*T))
    (hb : 0 ≤ b) (ht : 0 ≤ T) (d : ℕ) {x : ℝ} (hx : E n k x) :
    x ≤ exp (charge A b T d n k) :=
  finite_bound hs (fun he _ => hc he) hb ht d hx le_rfl

end Balance.Sharp

end TensorOS
