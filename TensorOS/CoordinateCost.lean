module

public import TensorOS.Coordinates
public import TensorOS.Quantitative

@[expose] public section

/-!
# Absorbing dimension-dependent constants into OS II estimates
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
namespace Coordinates
variable {n s : ℕ}
open Real (exp)

def base (s : ℕ) := (5*exp 1)^s

lemma base_pos (s : ℕ) : 0 < base s := by unfold base; positivity

lemma loss_factorial (hn : 0 < n) (s : ℕ) :
    loss n s ≤ base s ^ n * (n.factorial:ℝ)^s := by
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (n:ℝ)^n ≤ (exp 1)^n * (n.factorial:ℝ) := by
    rw [← Real.exp_nat_mul,mul_one,← div_le_iff₀ (by positivity)]
    exact Real.pow_div_factorial_le_exp n (by positivity) n
  calc
    _ ≤ ((5:ℝ)*n)^(n*s) := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    _ = (5^n*(n:ℝ)^n)^s := by rw [pow_mul,mul_pow]
    _ ≤ (5^n*((exp 1)^n*(n.factorial:ℝ)))^s := by gcongr
    _ = _ := by rw [← mul_assoc,← mul_pow,mul_pow,← pow_mul, Nat.mul_comm n, pow_mul,base]

lemma loss_quadratic (hn : 0 < n) (s : ℕ) :
    loss n s ≤ ((10:ℝ)^s)^(n^2) := by
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (↑(n*4:ℕ) : ℝ)+1 ≤ 10^n := by
    rw [show (10:ℝ) = 5*2 by norm_num]
    exact Rates.power_linear hn (by norm_num) (by push_cast; linarith)
  unfold loss
  apply (pow_le_pow_left₀ (by positivity) hh (n*s)).trans_eq
  rw [← pow_mul,← pow_mul,show n*(n*s) = s*n^2 by ring]

lemma geometric_factorial {b : ℝ} (hb : 0 < b) :
    ∃ q : ℕ, ∀ n : ℕ, b^n ≤ (2:ℝ)^q * (n.factorial:ℝ)^q := by
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
  refine ⟨q,fun n => ?_⟩
  have hp : (2:ℝ)^n ≤ 2 * (n.factorial:ℝ) := by
    induction n with
    | zero => norm_num
    | succ j ih =>
      rcases j with _|j
      · norm_num
      rw [pow_succ,Nat.factorial_succ (j+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hh : (2:ℝ) ≤ (j:ℝ) + 1 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      exact (mul_le_mul ih hh (by norm_num) (by positivity)).trans_eq (by push_cast; ring)
  apply (pow_le_pow_left₀ hb.le hq.le n).trans
  rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hp _

lemma input {α γ : ℝ} (ha : 0 < α) (hn : 0 < n) (f : Test n) (s : ℕ) :
    α * (n.factorial:ℝ)^γ * original n (n*s) f ≤
      α * base s ^ n * (n.factorial:ℝ)^(γ+s) * aritySeminorm n s f := by
  apply (mul_le_mul_of_nonneg_left (original_le f s) (by positivity :
    0 ≤ α * (n.factorial:ℝ)^γ)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (loss_factorial hn s) (by positivity : 0 ≤ aritySeminorm n s f))
    (by positivity : 0 ≤ α * (n.factorial:ℝ)^γ)).trans_eq
  rw [Real.rpow_add (by positivity),Real.rpow_natCast]
  ring

lemma order_succ (f : Test n) (s : ℕ) : aritySeminorm n s f ≤ aritySeminorm n (s+1) f := by
  have hh : n*s ≤ n*(s+1) := by gcongr; omega
  have hk : aritySeminorm n s ≤ aritySeminorm n (s+1) :=
    Finset.sup_mono (Finset.Iic_subset_Iic.mpr ⟨hh,hh⟩)
  exact hk f

end Coordinates

end TensorOS
