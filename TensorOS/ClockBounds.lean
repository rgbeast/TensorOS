module

public import TensorOS.TimeLift

@[expose] public section

/-!
# Uniform estimates for the time section on bounded and unbounded rays

The change from an interior estimate to a far-ray estimate follows
TensorWightman v1.0.0, ForwardSpectrum.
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
open TimeSections (up up_mem)
namespace Chronos
open Complex (I)
variable {n : ℕ} {G : FunctionAt n} {a : Events n → ℂ} {u w : Fin n → ℝ}
  {v : Events n} {T : Functional n}

lemma clock_margin {z : ComplexPoints n} {c : ℝ} (hc : 0 < c)
    (hm : Forward.Margin (afterFirst n) c (imagPart z)) : Margin c (clock z) := by
  have hz : z ∈ domain (afterFirst n) := fun i hi => hc.trans_le (hm i hi)
  have hs : StrictMono (fun i => (clock z i).re) := clock_mem hz
  intro i j hij
  let k : Fin n := ⟨j.val - 1,by omega⟩
  have hik : i ≤ k := Fin.le_def.mpr (by dsimp [k]; omega)
  have hj : j.val ≠ 0 := by omega
  have h := hm j hj
  rw [Forward.margin,Forward.step,dite_eq_right hj,Pi.sub_apply] at h
  refine (add_le_add_left (show (clock z i).re ≤ (clock z k).re from hs.monotone hik) c).trans ?_
  rw [clock_re,clock_re]
  exact (le_sub_iff_add_le'.mp (h.trans (sub_le_self _ (norm_nonneg _))))

lemma clock_norm (z : ComplexPoints n) : ‖clock z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [clock,norm_mul,norm_neg,Complex.norm_I,one_mul]
  exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)

lemma coordinates_norm (z : ComplexPoints n) : ‖Forward.realPart z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (z i j)).trans
    ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _))

lemma Continues.estimate (h : Continues a G) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ z,
      Forward.Margin (afterFirst n) c (imagPart z) →
      ‖wave G z‖ ≤ C * (1+‖z‖+c⁻¹)^N := by
  obtain ⟨C,N,hC,hh⟩ := h.bound
  refine ⟨C*2^N,N,by positivity,fun c hc hu z hm => ?_⟩
  apply (hh _ _ c hc hu (clock_margin hc hm)).trans
  rw [mul_assoc,← mul_pow,weight]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  linarith [clock_norm z,coordinates_norm z,inv_pos.mpr hc]

theorem Continues.height (h : Continues a G) :
    HeightBound (afterFirst n) (wave G) := by
  obtain ⟨C,N,hC,he⟩ := h.estimate
  intro R hR
  refine ⟨C * (1+R+(1:ℝ)⁻¹)^N,N,N,by positivity,fun _ c hc hc' x y hr hm => ?_⟩
  apply (he c hc hc' _ (by rw [imag_point]; exact hm)).trans
  rw [mul_div_assoc,mul_assoc,← div_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  simpa using! scaled_bound hc hc' zero_lt_one hr x

theorem Continues.far (h : Continues a G) : Far (afterFirst n) (wave G) := by
  intro y hy
  obtain ⟨C,N,hC,he⟩ := h.estimate
  obtain ⟨c,hc,hc',hm⟩ := Forward.margin_exists hy
  refine ⟨C * (1+‖y‖+c⁻¹)^N,N,N,by positivity,fun t ht x => ?_⟩
  have ht' := zero_le_one.trans ht
  have ha : Forward.Margin (afterFirst n) c (imagPart (point x (t • y))) := by
    rw [imag_point]
    intro i hi
    rw [margin_smul ht']
    exact (le_mul_of_one_le_left hc.le ht).trans (mul_le_mul_of_nonneg_left (hm i hi) ht')
  apply (he c hc hc' _ ha).trans
  rw [mul_assoc C,mul_assoc C,← mul_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  have hb := point_norm x (t • y)
  rw [norm_smul,Real.norm_of_nonneg ht'] at hb
  calc
    _ ≤ 1 + (‖x‖ + t * ‖y‖) + c⁻¹ := by gcongr
    _ ≤ t * (1 + ‖x‖ + ‖y‖ + c⁻¹) := by
      nlinarith [le_mul_of_one_le_left (norm_nonneg x) ht, le_mul_of_one_le_left (inv_nonneg.mpr hc.le) ht]
    _ ≤ _ := by
      rw [mul_assoc,mul_left_comm (1+‖y‖+c⁻¹)]
      apply mul_le_mul_of_nonneg_left _ ht'
      nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg x),
        mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg x)]

end Chronos

end TensorOS
