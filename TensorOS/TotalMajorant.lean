module

public import TensorOS.LinearDegree
public import TensorOS.JointTimes

@[expose] public section

/-!
# Summation with a single total-degree loss

Split the geometric decay into two factors. The first absorbs the
polynomial in the sum of degrees. Each coordinate of the second is
summed with exponent zero.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {s C H : ℝ} {d : ℕ}
    {f : (ι → ℕ) → ℂ} {w : ι → ℂ}

lemma one_polynomial (hs : 0 ≤ s) (hu : s < 1) (d M : ℕ) :
    ((M:ℝ)+5)^d * s^M ≤ 5^d * envelope d s := by
  have hb := mass_sum hs hu d {M}
  rw [sum_singleton,mass] at hb
  calc
    _ ≤ (5*((M:ℝ)+1))^d * s^M := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) M]
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ hb
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)

lemma geometric_split (s : ℝ) (m : ι → ℕ) :
    ∏ i, (2 * (s^2)^(m i)) = s^(∑ i, m i) * ∏ i, mass 0 s (m i) := by
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [mass,pow_zero,mul_one,sq]
  ring

lemma total_term (h : TotalGrowth f C d) (hs : 0 ≤ s) (hu : s < 1)
    (hw : ∀ i, decay ‖w i‖ ≤ s^2) (m : ι → ℕ) :
    ‖term f m w‖ ≤ majorant (C * (5^d * envelope d s)) 0 (fun _ => s) m := by
  let M := ∑ i, m i
  have hb : ‖multBasis m w‖ ≤ s^M * ∏ i, mass 0 s (m i) := by
    rw [← geometric_split,multBasis,norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => upper (by nlinarith : s^2 < 1) (hw i) _)
  rw [term,norm_mul,mul_comm]
  apply (mul_le_mul (h.2 m) hb (norm_nonneg _) (mul_nonneg h.1 (by positivity))).trans
  rw [← mul_assoc, mul_assoc C,majorant]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_polynomial hs hu d M) h.1)
    (prod_nonneg fun _ _ => mass_nonneg hs _ _)

theorem TotalGrowth.disk_bound (h : TotalGrowth f C d) (hs : 0 ≤ s) (hu : s < 1)
    (hw : ∀ i, decay ‖w i‖ ≤ s^2) :
    ‖series f w‖ ≤ C * (5^d * envelope d s) * (2 * (1-s)⁻¹)^(Fintype.card ι) := by
  have hC : 0 ≤ C * (5^d * envelope d s) := by
    have := sub_pos.mpr hu
    have := h.1
    unfold envelope
    positivity
  have hi := majorant_summable (ι := ι) hC (fun _ => hs) (fun _ => hu) 0
  have he := total_term h hs hu hw
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hi
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply (hsum.tsum_le_tsum he hi).trans
  apply (majorant_tsum hC (fun _ => hs) (fun _ => hu) 0).trans
  simp [envelope]

end Newton

end TensorOS
