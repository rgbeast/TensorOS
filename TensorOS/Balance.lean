module

public import TensorOS.NewtonGrid

@[expose] public section

/-!
# Quantitative recursion for reflected words

The number of marked gaps never increases along a branch. Each cut
removes exactly one mark on average, while the average arity is unchanged.
All estimates are exponential inequalities and also apply to zero values.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Balance

abbrev Class := ℕ → ℕ → ℝ → Prop

/-- A cut at a median marked gap followed by Cauchy–Schwarz. The two
children count the fields and marks in the reflected doubled words. -/
structure Splits (E : Class) : Prop where
  nonneg : ∀ {n k x}, E n k x → 0 ≤ x
  positive : ∀ {n k x}, E n k x → 0 < n
  cut : ∀ {n k x}, E n k x → 0 < k →
    ∃ p q i j u v, E p i u ∧ E q j v ∧
      p+q = 2*n ∧ i+j+2 = 2*k ∧ i ≤ k ∧ j ≤ k ∧ x^2 ≤ 4*u*v

def loss (K d : ℕ) (T : ℝ) := Real.exp (-(d:ℝ) / (K+1)) * T

def cost (A b : ℝ) (n d : ℕ) := A + b * (Real.log n + d)

def charge (A b T : ℝ) (K d n k : ℕ) :=
  n * cost A b n d + k * (1 + loss K d T)

variable {A b T : ℝ} {K k n d : ℕ}

lemma cost_le {p : ℕ} (hb : 0 ≤ b) (hp : 0 < p) (h : p ≤ 2*n) :
    cost A b p d ≤ cost A b n (d+1) := by
  have hn : 0 < n := by omega
  have he := Real.log_le_log (by positivity : 0 < (p:ℝ))
    (show (p:ℝ) ≤ 2*n by exact_mod_cast h)
  rw [Real.log_mul (by norm_num) (by positivity)] at he
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hb
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma loss_succ (ht : 0 ≤ T) (hk : k ≤ K) :
    ((k:ℝ)-1)*loss K d T ≤ k*loss K (d+1) T := by
  have hk' : (k:ℝ) ≤ K := by exact_mod_cast hk
  have he : (k:ℝ) - 1 ≤ k * Real.exp (-1 / ((K:ℝ)+1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg k))
    field_simp
    linarith
  rw [loss,loss,Nat.cast_succ,show -((d:ℝ)+1)/(K+1) = -1/(K+1) + (-d)/(K+1) by ring,
    Real.exp_add,mul_assoc,← mul_assoc (k:ℝ)]
  exact mul_le_mul_of_nonneg_right he (by positivity)

lemma step {p q i j : ℕ} (hb : 0 ≤ b) (ht : 0 ≤ T) (hk : k ≤ K)
    (hp : 0 < p) (hq : 0 < q) (hn : p+q = 2*n) (hi : i+j+2 = 2*k) :
    2 + charge A b T K d p i + charge A b T K d q j ≤ 2 * charge A b T K (d+1) n k := by
  have h₁ := mul_le_mul_of_nonneg_left
    (cost_le (A := A) (d := d) hb hp (show p ≤ 2*n by omega)) (Nat.cast_nonneg p)
  have h₂ := mul_le_mul_of_nonneg_left
    (cost_le (A := A) (d := d) hb hq (show q ≤ 2*n by omega)) (Nat.cast_nonneg q)
  have hn' : (p:ℝ)+q = 2*n := by exact_mod_cast hn
  have hi' : (i:ℝ)+j+2 = 2*k := by exact_mod_cast hi
  unfold charge
  linarith only [h₁,h₂,congrArg (· * cost A b n (d+1)) hn',
    congrArg (· * (1 + loss K d T)) hi', loss_succ (d := d) ht hk]

theorem induction_bound {E : Class} (hs : Splits E)
    (hc : ∀ {n k x}, E n k x → x ≤ Real.exp (n * (A+b*Real.log n) + k*T))
    (hb : 0 ≤ b) (ht : 0 ≤ T) (d : ℕ) {x : ℝ} (hx : E n k x) (hk : k ≤ K) :
    x ≤ Real.exp (charge A b T K d n k) := by
  induction d generalizing n k x with
  | zero =>
    refine (hc hx).trans (Real.exp_le_exp.mpr ?_)
    simp only [charge,cost,loss,Nat.cast_zero,add_zero,neg_zero,zero_div,Real.exp_zero,one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  | succ d ih =>
    by_cases hk0 : k = 0
    · subst k
      apply (hc hx).trans
      simp only [charge,cost,Nat.cast_zero,zero_mul,add_zero,Real.exp_le_exp]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨p,q,i,j,u,v,hu,hv,hn,hi,hil,hjl,hb'⟩ := hs.cut hx (Nat.pos_of_ne_zero hk0)
    have hu' := ih hu (hil.trans hk)
    have hv' := ih hv (hjl.trans hk)
    have h4 : (4:ℝ) ≤ Real.exp 2 := by linarith [show (2:ℝ)^2 ≤ Real.exp 2 by simpa using Newton.two_pow 2]
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    refine hb'.trans ((mul_le_mul
      (mul_le_mul h4 hu' (hs.nonneg hu) (Real.exp_pos _).le) hv' (hs.nonneg hv)
        (by positivity)).trans ?_)
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
    exact step hb ht hk (hs.positive hu) (hs.positive hv) hn hi

end Balance

end TensorOS
