module

public import TensorOS.Balance

@[expose] public section

/-!
# Logarithmic cut depth and polynomial coefficient growth

No uniform bound on the largest arity encountered at a cut is needed.
Its logarithm increases by at most one at each step.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Balance
open Real

def depth (k M : ℕ) := ⌈((k:ℝ)+1) * (2 * log ((M:ℝ)+5))⌉₊

lemma log_nonneg' (M : ℕ) : 0 ≤ log ((M:ℝ)+5) :=
  log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])

lemma depth_bound (k M : ℕ) :
    (depth k M : ℝ) ≤ ((k:ℝ)+1) * (2*log ((M:ℝ)+5)) + 1 := by
  have hp := log_nonneg' M
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem loss_bound (k M : ℕ) : loss k (depth k M) (((M:ℝ)+5)^2) ≤ 1 := by
  have h : ((k:ℝ)+1) * (2*log ((M:ℝ)+5)) ≤ (depth k M:ℝ) := Nat.le_ceil _
  have h₁ : -(depth k M:ℝ) / (k+1) ≤ -(2*log ((M:ℝ)+5)) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₂ : exp (2*log ((M:ℝ)+5)) = ((M:ℝ)+5)^2 := by
    rw [two_mul,exp_add,exp_log (by positivity),sq]
  rw [loss,← h₂,← exp_add,exp_le_one_iff]
  linarith

def degree (b n k : ℕ) := 2*n*b*(k+1)

def constant (A : ℝ) (b n k : ℕ) := exp (n*(A+b*(log n+1)) + 2*k)

lemma constant_pos (A : ℝ) (b n k : ℕ) : 0 < constant A b n k := exp_pos _

lemma total (A : ℝ) (b n k M : ℕ) :
    exp (charge A b (((M:ℝ)+5)^2) k (depth k M) n k) ≤
      constant A b n k * ((M:ℝ)+5)^degree b n k := by
  rw [constant,← exp_log (by positivity : (0:ℝ) < M+5)]
  rw [← exp_nat_mul _ (degree b n k),← exp_add,exp_le_exp,exp_log (by positivity)]
  unfold degree charge cost
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (depth_bound k M)
    (show (0:ℝ) ≤ n*b by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (loss_bound k M) (Nat.cast_nonneg (α := ℝ) k)
  linarith only [h₁,h₂]

theorem polynomial {E : Class} {A : ℝ} {b M n k : ℕ} {x : ℝ} (hs : Splits E)
    (hc : ∀ {p i y}, E p i y → y ≤ exp (p * (A+b*log p) + i*((M:ℝ)+5)^2))
    (hx : E n k x) :
    x ≤ constant A b n k * ((M:ℝ)+5)^degree b n k :=
  (induction_bound hs hc (by positivity) (by positivity) (depth k M) hx le_rfl).trans
    (total A b n k M)

end Balance

end TensorOS
