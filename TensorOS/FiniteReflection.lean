module

public import TensorOS.SharpBalance
public import TensorOS.ReflectionClass

@[expose] public section

/-!
# Subexponential coefficient bounds from finitely many arities
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset Real
variable {I ι : Type} {K : PairKernel I} {E : Ensemble} {n k M : ℕ} {ε A : ℝ}

/-- The real data may have arbitrary growth with the arity. -/
def BoundedArity (E : Ensemble) : Prop :=
  ∀ n, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] {f : (ι → ℕ) → ℂ}, E ι n f → ∀ j, ‖f j‖ ≤ C

lemma BoundedArity.window (hb : BoundedArity E) (hs : ClosedUnderCuts K E) (L : ℕ) :
    ∃ A : ℝ, ∀ M : ℕ, ∀ {n k x}, coefficients E M n k x → n ≤ L →
      x ≤ exp (n * (A+0*log n) + k*(8*(M:ℝ))) := by
  choose C hp hc using hb
  let A := ∑ n ∈ range (L+1), C n
  refine ⟨A,?_⟩
  rintro M n _ _ ⟨ι,fi,f,m,he,rfl,hm,rfl⟩ hn
  have h₀ : C n ≤ A := single_le_sum (f := C) (fun i _ => hp i) (mem_range.mpr (by omega))
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hs.positive he
  have h₂ : A ≤ n*A := le_mul_of_one_le_left ((hp n).trans h₀) h₁
  rw [exp_add,zero_mul,add_zero]
  apply multCoeff_linear hm
  intro j
  exact (hc n he j).trans (by linarith [Real.add_one_le_exp (n*A)])

lemma finite_depth (k : ℕ) (hε : 0 < ε) : ∃ d : ℕ, 2^k * exp (-(d:ℝ)/4) * 8 ≤ ε := by
  let c : ℝ := 2^k * 8
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨d,hd⟩ := exists_nat_gt (-4*log (ε/c))
  refine ⟨d,?_⟩
  rw [mul_comm (2^k),mul_assoc,← le_div_iff₀ hc,← le_log_iff_exp_le (div_pos hε hc)]
  linarith

variable [Fintype ι]

def SmallGrowth (f : (ι → ℕ) → ℂ) (C ε : ℝ) := 0 ≤ C ∧
  ∀ m, ‖multCoeff m f‖ ≤ C * exp (ε * ((∑ i, m i : ℕ):ℝ))

/-- A fixed reflection tree suffices for every degree at a given exponential rate. -/
theorem ClosedUnderCuts.subexponential (hs : ClosedUnderCuts K E) (h : ReflectionKernel K)
    (hb : BoundedArity E) (n : ℕ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : (ι → ℕ) → ℂ, E ι n f → SmallGrowth f C ε := by
  obtain ⟨d,hd⟩ := finite_depth (Fintype.card ι) hε
  obtain ⟨A,ha⟩ := hb.window hs (n*2^d)
  refine ⟨exp (n*A+Fintype.card ι),(exp_pos _).le,fun f hf => ⟨(exp_pos _).le,fun m => ?_⟩⟩
  let M := ∑ i, m i
  have he : coefficients E M n (Fintype.card ι) ‖multCoeff m f‖ :=
    ⟨ι,inferInstance,f,m,hf,rfl,fun i => single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ i),rfl⟩
  apply (Balance.Sharp.finite_bound (hs.coefficient_split h M) (ha M) le_rfl (by positivity)
    d he le_rfl).trans
  rw [← exp_add,exp_le_exp,Balance.Sharp.charge,Balance.cost,zero_mul,add_zero,← mul_assoc _ 8]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg M)) _

end Newton

end TensorOS
