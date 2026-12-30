module

public import TensorOS.QuantitativeOrder
public import TensorOS.ReflectedCriterion

@[expose] public section

/-!
# Moving an ordered chart to a positive-time packet

Translating by one plus the event radius keeps the first time positive.
The parameter in a reflected test is half the guaranteed time gap.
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

open Gaps Separated
namespace SafeChart
variable {n : ℕ} {δ : ℝ} {x : Events n}

def height (n : ℕ) (δ : ℝ) := δ / (16 * (n:ℝ)^2)

lemma limits (hn : 0 < n) (hx : Spacing x δ) :
    0 < height n δ ∧ height n δ ≤ 1 := by
  have hd := hx.pos
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold height
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [hx.le_one]

lemma twice (n : ℕ) (δ : ℝ) : 2 * height n δ = δ / (8 * (n:ℝ)^2) := by
  unfold height
  rw [show (16:ℝ) * (n:ℝ)^2 = 2 * (8 * (n:ℝ)^2) by ring,← div_div]
  ring

def up (y : Events n) := y + fun _ => time (‖y‖+1)

lemma radius (y : Events n) : ‖up y‖ ≤ 1 + 2*‖y‖ := by
  have ht : ‖(fun _ : Fin n => time (‖y‖+1))‖ ≤ ‖y‖+1 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (time_norm _).trans_eq (abs_of_nonneg (by positivity))
  unfold up
  exact (norm_add_le _ _).trans (by linarith only [ht])

lemma safe {y : Events n} {d : ℝ} (hd : d ≤ 1) (hy : Chart.ordered (2*d) y) :
    Safe d (fun j => up y j 0) := by
  simp only [Safe,up,Pi.add_apply,time_time]
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · have he : |y j 0| ≤ ‖y‖ := (norm_le_pi_norm (y j) 0).trans (norm_le_pi_norm y j)
    linarith [(abs_le.mp he).1]
  · linarith [hy i j hij]

lemma positive {y : Events n} {d : ℝ} (hd : 0 < d)
    (h : Safe d (fun j => y j 0)) : y ∈ positiveTimes n :=
  ⟨fun i j hij => by linarith [h.2 _ _ hij],fun j => hd.trans_le (h.1 j)⟩

/-- All losses in moving a separated configuration into a safe packet
are polynomial in the arity. -/
lemma budget (hn : 0 < n) (hx : Spacing x δ) (p : Chart n) :
    (n:ℝ) * Sites.size ‖up (p.place x)‖ (height n δ) ≤
      24 * (n:ℝ)^3 * ((1+‖x‖)/δ) := by
  have hd := hx.pos
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ h1
  have ha : 1+‖up (p.place x)‖ ≤ 8 * (n:ℝ)^2 * ((1+‖x‖)/δ) := by
    have hl : 1+‖x‖ ≤ (1+‖x‖)/δ := le_div_self (by positivity) hd hx.le_one
    calc
      _ ≤ 8 * (1+‖x‖) := by linarith [p.bound x,radius (p.place x)]
      _ ≤ 8 * (n:ℝ)^2 * ((1+‖x‖)/δ) := by
        exact mul_le_mul (by linarith) hl (by positivity) (by positivity)
  have hb : (height n δ)⁻¹ ≤ 16 * (n:ℝ)^2 * ((1+‖x‖)/δ) := by
    rw [height,inv_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (norm_nonneg _))) hd.le
  unfold Sites.size
  apply (mul_le_mul_of_nonneg_left (add_le_add ha hb) (Nat.cast_nonneg n)).trans_eq
  ring

end SafeChart

end TensorOS
