module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-!
# A Hilbert space of all coordinate monomials near zero
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Real NNReal ENNReal InnerProductSpace

namespace TensorOS.Gram

variable {ι : Type} {n : ℕ}

abbrev V (ι : Type) := ι → ℝ
abbrev Key (ι : Type) := Σ n : ℕ, Fin n → ι
abbrev Space (ι : Type) := lp (fun _ : Key ι => ℝ) 2

def unit (a : Key ι) : Space ι := by
  classical
  exact lp.single 2 a 1

@[simp] lemma norm_unit (a : Key ι) : ‖unit a‖ = 1 := by
  classical
  rw [unit,lp.norm_single (by norm_num),norm_one]

lemma unit_eq (a : Key ι) : unit a a = 1 := by
  classical
  rw [unit,lp.single_apply_self]

lemma unit_ne {a b : Key ι} (h : b ≠ a) : unit a b = 0 := by
  classical
  rw [unit,lp.single_apply_ne _ _ _ h]

variable [Fintype ι]

def term (a : Fin n → ι) : ContinuousMultilinearMap ℝ (fun _ : Fin n => V ι) (Space ι) :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (unit ⟨n,a⟩)).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (a j))

omit [Fintype ι] in
lemma term_apply (a : Fin n → ι) (v : Fin n → V ι) :
    term a v = (∏ j, v j (a j)) • unit ⟨n,a⟩ := by
  rw [term,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply]
  rfl

lemma norm_term (a : Fin n → ι) : ‖term a‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  rw [term_apply,norm_smul,norm_unit,mul_one,one_mul,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm (v j) (a j)

def series (ι : Type) [Fintype ι] : FormalMultilinearSeries ℝ (V ι) (Space ι) :=
  fun _ => ∑ a, term a

lemma norm_series (n : ℕ) : ‖series ι n‖ ≤ (Fintype.card ι : ℝ)^n := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => norm_term a).trans ?_)
  simp

lemma radius_pos (ι : Type) [Fintype ι] : 0 < (series ι).radius := by
  let d : ℝ≥0 := Fintype.card ι + 1
  have hd : 0 < d := by unfold d; positivity
  refine lt_of_lt_of_le (show 0 < (↑(d⁻¹) : ℝ≥0∞) by positivity)
    ((series ι).le_radius_of_bound 1 ?_)
  intro n
  have h : (Fintype.card ι : ℝ) ≤ d := by simp [d]
  rw [NNReal.coe_inv]
  refine (mul_le_mul_of_nonneg_right
    ((norm_series n).trans (pow_le_pow_left₀ (by positivity) h n)) (by positivity)).trans ?_
  rw [← mul_pow,mul_inv_cancel₀ (by positivity),one_pow]

abbrev Region (ι : Type) [Fintype ι] := Metric.eball (0 : V ι) (series ι).radius
def feature (x : V ι) := (series ι).sum x

lemma analytic_feature : AnalyticAt ℝ (feature (ι := ι)) 0 :=
  ((series ι).hasFPowerSeriesOnBall (radius_pos ι)).analyticAt

lemma coordinate {x : V ι} (hx : x ∈ Region ι) (a : Fin n → ι) :
    feature x ⟨n,a⟩ = ∏ j, x (a j) := by
  classical
  let L := lp.evalCLM ℝ (fun _ : Key ι => ℝ) 2 ⟨n,a⟩
  have hl := L.hasSum ((series ι).hasSum hx)
  refine hl.unique ((hasSum_ite_eq n (∏ j, x (a j))).congr_fun ?_)
  intro k
  change (series ι k (fun _ => x)) ⟨n,a⟩ = _
  rw [series,sum_apply,lp.coeFn_sum,Finset.sum_apply]
  simp only [term_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : k = n
  · subst k
    rw [ite_eq_left rfl,Finset.sum_eq_single a]
    · rw [unit_eq,mul_one]
    · intro b _ hb
      rw [unit_ne (by simpa using Ne.symm hb),mul_zero]
    · simp
  rw [ite_eq_right h,Finset.sum_eq_zero]
  intro b _
  rw [unit_ne (fun he => h (congrArg Sigma.fst he.symm)),mul_zero]

end TensorOS.Gram
