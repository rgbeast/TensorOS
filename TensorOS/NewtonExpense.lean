module

public import TensorOS.CommonRadius

@[expose] public section

/-!
# Dependence of the Newton sum on arity

Only the factorial of one arity-linear degree occurs. The constant may
grow as an exponential of a quadratic in arity, as in OS-II R0'.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Rates
open Balance.Sharp Real
variable {C B L W : ℝ} {n k b d : ℕ}

/-- A common upper bound for the elementary factors in the estimate. -/
structure Budget (C B L W : ℝ) (n b : ℕ) : Prop where
  unit : 1 ≤ B
  seed : C ≤ B
  radius : L ≤ B
  weight : W ≤ B
  index : (8:ℝ)*b ≤ B
  number : 40 ≤ B
  exp_n : Real.exp n ≤ B

namespace Budget

variable (h : Budget C B L W n b)

include h

lemma arity : (n:ℝ) ≤ B := by linarith [add_one_le_exp n,h.exp_n]

lemma exponential (hk : k ≤ n) (hn : 0 < n) :
    exp (4*(k:ℝ)+1) ≤ B^5 ∧ exp ((k:ℝ)+1) ≤ B^2 := by
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h.exp_n 5)
    rw [← exp_nat_mul,exp_le_exp]
    norm_num
    linarith
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h.exp_n 2)
  rw [← exp_nat_mul,exp_le_exp]
  norm_num
  linarith

lemma constant_le (hc : 0 < C) (hl : 0 < L) (hk : k ≤ n) (hn : 0 < n) :
    constant (log (C*L^b)) b n k ≤ B^((1+7*b)*n + 2) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he : exp (log (C*L^b) + b*(log n+4*k+1)) =
      (C*L^b)*((n:ℝ)*exp (4*(k:ℝ)+1))^b := by
    rw [exp_add,exp_log (by positivity),exp_nat_mul,add_assoc (log _),exp_add,exp_log hn']
  obtain ⟨h₁,h₂⟩ := h.exponential hk hn
  have hp := h.unit
  have hu : (C*L^b)*((n:ℝ)*exp (4*(k:ℝ)+1))^b ≤ B^(1+7*b) := by
    calc
      _ ≤ (B*B^b)*(B*B^5)^b :=
        mul_le_mul (mul_le_mul h.seed (pow_le_pow_left₀ hl.le h.radius b) (by positivity)
          (by positivity))
          (pow_le_pow_left₀ (by positivity)
            (mul_le_mul h.arity h₁ (exp_pos _).le (by positivity)) _) (by positivity) (by positivity)
      _ = _ := by
        rw [mul_assoc,← mul_pow, show B*(B*B^5) = B^7 by ring,
          ← pow_mul,pow_add B 1,pow_one]
  rw [constant,add_assoc _ (k:ℝ),exp_add,exp_nat_mul,he,pow_add,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu _) h₂ (exp_pos _).le (by positivity)

lemma factorial_le : ((degree b n).factorial:ℝ) ≤ B^(2*degree b n) := by
  have hp := h.unit
  have he : (degree b n:ℝ) ≤ B^2 := by
    rw [degree,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,sq]
    exact mul_le_mul h.index h.arity (by positivity) (by positivity)
  rw [pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) he _)
  exact_mod_cast Nat.factorial_le_pow (degree b n)

lemma weight_le (hw : 0 ≤ W) :
    2*(10*W^3) ≤ B^4 ∧ 4*(10*W^3) ≤ B^4 := by
  have hp := h.unit
  rw [pow_succ' B 3,← mul_assoc (2:ℝ),← mul_assoc (4:ℝ)]
  constructor
  · exact mul_le_mul (by linarith [h.number]) (pow_le_pow_left₀ hw h.weight _) (by positivity)
      (by positivity)
  exact mul_le_mul (by linarith [h.number]) (pow_le_pow_left₀ hw h.weight _) (by positivity)
    (by positivity)

theorem expense_le (hc : 0 < C) (hl : 0 < L) (hw : 0 ≤ W) (hk : k ≤ n) (hn : 0 < n) :
    Newton.expense (constant (log (C*L^b)) b n k) (10*W^3) (degree b n) k ≤
      B^((64*b+16)*n) := by
  have hp := h.unit
  have h0 := constant_pos (log (C*L^b)) b n k
  obtain ⟨h₁,h₂⟩ := h.weight_le hw
  have h5 : (5:ℝ) ≤ B := by linarith [h.number]
  have h2 : (2:ℝ) ≤ B := by linarith
  let d := degree b n
  calc
    _ ≤ B^((1+7*b)*n + 2) * (B^d * (B * B^(2*d) * (B^4)^(d+1))) * (B^4)^k := by
      unfold Newton.expense
      gcongr
      · exact h.constant_le hc hl hk hn
      · exact h.factorial_le
    _ ≤ _ := by
      rw [← pow_succ',← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
      apply pow_le_pow_right₀ hp
      unfold d degree
      nlinarith

end Budget

def base (C : ℝ) (b : ℕ) := 40+C+8*b+exp 1

lemma base_one (hc : 0 < C) (b : ℕ) : 1 ≤ base C b := by
  unfold base
  linarith [exp_pos 1,Nat.cast_nonneg (α := ℝ) b]

theorem budget (hc : 0 < C) (hw : 1 ≤ W) (hl : L ≤ 4*W) (hn : 0 < n) (b : ℕ) :
    Budget C ((base C b)^n*W) L W n b := by
  have hu := base_one hc b
  have hd : base C b ≤ base C b ^ n := le_self_pow₀ hu hn.ne'
  have he : base C b ^ n ≤ base C b ^ n*W := le_mul_of_one_le_right (by positivity) hw
  have hv : W ≤ base C b ^ n*W := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu)
  have ht := hd.trans he
  have ha : exp 1 ≤ base C b := by unfold base; linarith [Nat.cast_nonneg (α := ℝ) b]
  have hh : 40+C+8*b ≤ base C b := le_add_of_nonneg_right (exp_pos _).le
  have h₄ : 4 ≤ base C b := by linarith [Nat.cast_nonneg (α := ℝ) b]
  refine ⟨hw.trans hv,?_,hl.trans (mul_le_mul_of_nonneg_right (h₄.trans hd) (by positivity)),
    hv,?_,?_,?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) b]
  · linarith
  · linarith [Nat.cast_nonneg (α := ℝ) b]
  · exact (by rw [← exp_nat_mul,mul_one] : exp n = exp 1 ^ n).le.trans
      ((pow_le_pow_left₀ (exp_pos _).le ha _).trans he)

lemma budget_power (D W : ℝ) (N n : ℕ) :
    (D^n * W)^(N*n) = (D^N)^(n^2) * W^(N*n) := by
  rw [mul_pow,← pow_mul,← pow_mul,show n*(N*n) = N*n^2 by ring]

end Rates

end TensorOS
