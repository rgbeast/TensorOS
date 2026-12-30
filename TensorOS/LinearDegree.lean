module

public import TensorOS.SharpBalance
public import TensorOS.ReflectionClass

@[expose] public section

/-!
# A Newton coefficient bound of arity-linear total degree
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Balance.Sharp
open Real

def depth (k M : ℕ) := ⌈4*((k:ℝ)+2*log ((M:ℝ)+5))⌉₊

lemma depth_bound (k M : ℕ) :
    (depth k M : ℝ) ≤ 4*((k:ℝ)+2*log ((M:ℝ)+5)) + 1 := by
  have hp := log_nonneg' M
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma loss_bound (k M : ℕ) : 2^k * exp (-(depth k M:ℝ)/4) * ((M:ℝ)+5)^2 ≤ 1 := by
  have h : 4*((k:ℝ)+2*log ((M:ℝ)+5)) ≤ (depth k M:ℝ) := Nat.le_ceil _
  have h₂ : exp (2*log ((M:ℝ)+5)) = ((M:ℝ)+5)^2 := by
    rw [two_mul,exp_add,exp_log (by positivity),sq]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Newton.two_pow k) (exp_pos _).le) (by positivity)).trans
  rw [← h₂,← exp_add,← exp_add,exp_le_one_iff]
  linarith

def degree (b n : ℕ) := 8*b*n

def constant (A : ℝ) (b n k : ℕ) := exp (n*(A+b*(log n+4*k+1)) + k+1)

lemma constant_pos (A : ℝ) (b n k : ℕ) : 0 < constant A b n k := exp_pos _

lemma total (A : ℝ) (b n k M : ℕ) :
    exp (charge A b (((M:ℝ)+5)^2) (depth k M) n k) ≤
      constant A b n k * ((M:ℝ)+5)^degree b n := by
  rw [constant,← exp_log (by positivity : (0:ℝ) < M+5)]
  rw [← exp_nat_mul _ (degree b n),← exp_add,exp_le_exp,exp_log (by positivity)]
  unfold degree charge cost
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (depth_bound k M)
    (show (0:ℝ) ≤ n*b by positivity)
  linarith only [h₁,loss_bound k M]

theorem polynomial {E : Class} {A : ℝ} {b M n k : ℕ} {x : ℝ} (hs : Splits E)
    (hc : ∀ {p i y}, E p i y → y ≤ exp (p * (A+b*log p) + i*((M:ℝ)+5)^2))
    (hx : E n k x) : x ≤ constant A b n k * ((M:ℝ)+5)^degree b n :=
  (induction_bound hs hc (by positivity) (by positivity) (depth k M) hx).trans
    (total A b n k M)

end Balance.Sharp

namespace Newton
open Balance.Sharp
variable {I ι : Type} [Fintype ι] {K : PairKernel I} {E : Ensemble} {A : ℝ} {b n : ℕ}
  {f : (ι → ℕ) → ℂ}

def TotalGrowth (f : (ι → ℕ) → ℂ) (C : ℝ) (d : ℕ) :=
  0 ≤ C ∧ ∀ m, ‖multCoeff m f‖ ≤ C * (((∑ i, m i : ℕ):ℝ)+5)^d

theorem ClosedUnderCuts.total_growth (hc : ClosedUnderCuts K E) (h : ReflectionKernel K)
    (hb : RealBound E A b) (he : E ι n f) :
    TotalGrowth f (constant A b n (Fintype.card ι)) (degree b n) := by
  refine ⟨(constant_pos _ _ _ _).le,fun m => ?_⟩
  apply Balance.Sharp.polynomial (hc.coefficient_split h (∑ i, m i))
    (RealBound.crude hb (∑ i, m i))
  exact ⟨ι,inferInstance,f,m,he,rfl,fun i => Finset.single_le_sum
    (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i),rfl⟩

end Newton

end TensorOS
