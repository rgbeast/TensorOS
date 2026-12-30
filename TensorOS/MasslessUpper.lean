module

public import TensorOS.MasslessPacking

@[expose] public section

/-!
# Uniform upper bounds at the critical factorial order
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

open scoped InnerProductSpace
open MeasureTheory
open Scalar (rank label)
open Separated
variable {n m : ℕ}

open Finset
variable {x : Events n} {δ : ℝ}

private lemma quadratic_bound (hδ : 0 < δ) (hs : Shell.EuclideanSep x δ)
    (m : Fin n → Bool) :
    |quadratic (array x) m| ≤ n * (72*(δ⁻¹)^2 * √(n : ℝ)) := by
  have h (i j : Fin n) : |edgeWeight (array x) m i j| ≤ array x i j := by
    have hn := entry_nonneg x i j
    unfold edgeWeight
    cases m i <;> cases m j <;> simp [bit,hn,abs_of_nonneg (div_nonneg hn (by norm_num : (0:ℝ) ≤ 2))]
  apply (abs_sum_le_sum_abs _ _).trans
  suffices ∑ i, |∑ j, edgeWeight (array x) m i j| ≤ ∑ _ : Fin n, 72*(δ⁻¹)^2 * √(n:ℝ) by
    simpa using this
  exact sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun j _ => h i j).trans (row_bound hδ hs i))

lemma power_bound (n k : ℕ) :
    (n : ℝ)^k / k.factorial ≤ (Real.exp 1)^n := by
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.pow_div_factorial_le_exp n (by positivity) _

lemma scaled_moment (hδ : 0 < δ) (hs : Shell.EuclideanSep x δ) {k : ℕ}
    (h : 2*k = n) :
    |moment (array x)| ≤ (2*Real.exp 1*72)^n * (√(n:ℝ))^k * (δ⁻¹)^n := by
  let R := 72*(δ⁻¹)^2 * √(n:ℝ)
  have ha : |difference (array x) k| ≤ 2^n * ((n:ℝ)*R)^k := by
    have he : 2^n * ((n:ℝ)*R)^k = ∑ _ : Fin n → Bool, ((n:ℝ)*R)^k := by
      simp
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro m _
    rw [abs_mul,abs_sign,one_mul,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (quadratic_bound hδ hs m) _
  rw [moment_even (k := k) _ (by simpa),abs_div,abs_of_nonneg (by positivity : 0 ≤ (k.factorial:ℝ))]
  apply (div_le_div_of_nonneg_right ha (by positivity)).trans
  calc
    _ = 2^n * ((n:ℝ)^k / k.factorial) * 72^k * (√(n:ℝ))^k * (δ⁻¹)^n := by
      unfold R
      rw [show (δ⁻¹)^n = ((δ⁻¹)^2)^k by rw [← pow_mul,h]]
      simp only [mul_pow]
      ring
    _ ≤ _ := by
      rw [mul_pow (2*Real.exp 1),mul_pow]
      have hp := power_bound n k
      have hk : k ≤ n := by omega
      gcongr
      norm_num

/-- The cost per site for arbitrary powers and all strictly positive separations. -/
def cost (p q : ℕ) := (2*Real.exp 1*72)^p * (Real.exp 1)^q

lemma one_le_cost (p q : ℕ) : 1 ≤ cost p q := by
  have h : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ h)

lemma factorial_cost (n : ℕ) : (n:ℝ)^n ≤ (Real.exp 1)^n * n.factorial :=
  (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp (power_bound n n)

theorem upper (p q : ℕ) (hp : p ≤ 4*q) (hn : 0 < n)
    (hδ : 0 < δ) (hs : Shell.EuclideanSep x δ) :
    |value p x| ≤ cost p q ^ n * (n.factorial:ℝ)^q * (δ⁻¹)^(n*p) := by
  have hcost : 0 < cost p q := zero_lt_one.trans_le (one_le_cost ..)
  let k := n/2
  have ha : |moment (array x)| ≤ (2*Real.exp 1*72)^n * (√(n:ℝ))^k * (δ⁻¹)^n := by
    by_cases h : 2*k = n
    · exact scaled_moment hδ hs h
    have hb : moment (array x) = 0 := by
      unfold k at h
      simp [moment,h]
    rw [hb,abs_zero]
    positivity
  have hb : (√(n:ℝ)^k)^p ≤ ((Real.exp 1)^n * n.factorial)^q := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (factorial_cost n) q)
    have hsq := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    calc
      _ ≤ √(n:ℝ)^(2*(n*q)) := by
        rw [← pow_mul]
        have hu : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
        refine pow_le_pow_right₀ hu ((Nat.mul_le_mul_left k hp).trans ?_)
        have hk : 2*k ≤ n := by unfold k; omega
        nlinarith [Nat.mul_le_mul_right q hk]
      _ = _ := by rw [pow_mul,hsq,pow_mul]
  rw [value,abs_pow]
  apply (pow_le_pow_left₀ (abs_nonneg _) ha p).trans
  rw [mul_pow,mul_pow]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (by positivity)).trans_eq
  unfold cost
  simp only [mul_pow,← pow_mul,Nat.mul_comm p n,Nat.mul_comm q n]
  ring

end TensorOS.Gaussian
