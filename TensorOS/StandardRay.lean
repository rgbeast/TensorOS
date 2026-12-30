module

public import TensorOS.UniformTemporal
public import TensorOS.TimeBoundary

@[expose] public section

/-!
# Quantitative bounds along one fixed ray

The equally spaced imaginary heights are enough to bound the common
boundary. The derivative along that direction costs at most n.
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
open MeasureTheory JointVacuum Forward
open TimeSections (up)
open Chronos
namespace Rates
variable {n w N q k : ℕ} {D s : ℝ}

def axis (n : ℕ) := up (standard n)

lemma axis_bound (n : ℕ) : ‖axis n‖ ≤ (n:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [axis,up_apply]
  apply (time_norm _).trans
  rw [standard,abs_of_nonneg (by positivity)]
  exact_mod_cast i.isLt.le

lemma axis_margin (hs : 0 < s) (x : Events n) :
    Chronos.Margin s (clock (point x (s • axis n))) := by
  intro i j hij
  simp only [clock_re,imag_point,Pi.smul_apply,axis,up_time,standard,smul_eq_mul]
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  nlinarith

lemma power_linear (hn : 0 < n) {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ a*n) :
    b ≤ (a*2)^n := by
  have hu : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [mul_pow]
  exact hb.trans (mul_le_mul (le_self_pow₀ ha hn.ne') hu (by positivity) (by positivity))

lemma axis_weight (hn : 0 < n) (hs : 0 < s) (hu : s ≤ 1) (x : Events n) :
    weight s (realPart (point x (s • axis n))) (clock (point x (s • axis n))) ≤
      12^n / s * (1+‖x‖) := by
  have hb : ‖s • axis n‖ ≤ (n:ℝ) := by
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (axis_bound _)
  have hh := scaled_bound hs hu zero_lt_one hb x
  rw [mul_one,inv_one] at hh
  have hv : 2 * (1 + (n:ℝ) + 1) ≤ 12^n := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [show (12:ℝ) = 6*2 by norm_num]
    exact power_linear hn (by norm_num) (by linarith)
  calc
    _ ≤ 2 * ((1 + n + (1:ℝ)) / s * (1+‖x‖)) := by
      unfold weight
      linarith [clock_norm (point x (s • axis n)),coordinates_norm (point x (s • axis n)),
        inv_pos.mpr hs]
    _ ≤ _ := by
      rw [← mul_assoc,← mul_div_assoc]
      gcongr

def RayRate (G : FunctionAt n) (D : ℝ) (N : ℕ) :=
  ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ x : Events n,
    ‖wave G (point x (s • axis n))‖ ≤ D^(n^2) * (1+‖x‖)^N / s^N

lemma ray_rate (hn : 0 < n) (hD : 1 ≤ D) {G : FunctionAt n}
    (h : ∀ (x : Events n) (z : Fin n → ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 → Chronos.Margin δ z →
      ‖G x z‖ ≤ D^(n^2) * weight δ x z ^ (q*n)) :
    RayRate G (D*12^q) (q*n) := by
  intro s hs hu x
  apply (h _ _ _ hs hu (axis_margin hs x)).trans
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold weight; positivity) (axis_weight hn hs hu x) (q*n))
    (pow_nonneg (zero_le_one.trans hD) (n^2))).trans_eq
  rw [mul_pow,div_pow,mul_pow D,← pow_mul,← pow_mul,show n*(q*n) = q*n^2 by ring]
  ring

end Rates

end TensorOS
