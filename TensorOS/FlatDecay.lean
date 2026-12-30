module

public import TensorOS.Spacing
public import TensorWightman.SpectralHalfspace

@[expose] public section

/-!
# An integrable majorant on the full zero-diagonal test space

One copy of the flat test pays for twice the inverse-distance loss.
A second copy pays for twice the polynomial growth at infinity.
Taking the square root yields a linear seminorm estimate.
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
open MeasureTheory
open scoped Forward
namespace Separated
variable {n : ℕ} {x : Events n} {δ C : ℝ} {N k : ℕ} {F : Events n → ℂ}

def Estimate (F : Events n → ℂ) (C : ℝ) (N : ℕ) : Prop :=
  ∀ x δ, Spacing x δ → ‖F x‖ ≤ C * ((1 + ‖x‖) / δ) ^ N

structure Moderate (F : Events n → ℂ) : Prop where
  continuous : ContinuousOn F (clear n)
  bound : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ Estimate F C N

def cost (N k : ℕ) (f : Test n) : ℝ :=
  Carriers.bound f 0 (2*N) +
    2^(2*(k+N)) * ((Finset.Iic (2*(k+N),0)).sup (schwartzSeminormFamily ℂ (Events n) ℂ)) f

lemma cost_pos (N k : ℕ) (f : Test n) : 0 ≤ cost N k f :=
  add_nonneg (Carriers.bound_nonneg _ _ _) (by positivity)

lemma cost_cont (N k n : ℕ) : Continuous (cost (n := n) N k) := by
  unfold cost Carriers.bound
  refine Continuous.add (continuous_finsetSum _ (fun i _ => ?_))
    (continuous_const.mul (Forward.finite_seminorm _ _))
  exact (schwartz_withSeminorms ℂ (Events n) ℂ).continuous_seminorm (0,i)

@[simp] lemma cost_zero (N k n : ℕ) : cost N k (0 : Test n) = 0 := by
  simp [cost,Carriers.bound]

lemma balance {R δ a P : ℝ} (hd : 0 < δ) (ha : 0 ≤ a) (hp : 0 ≤ P)
    (h₁ : a ≤ P * δ^(2*N)) (h₂ : R^(2*(k+N)) * a ≤ P) :
    R^(k+N) * a ≤ P * δ^N := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (R^(k+N) * a)^2 = (R^(2*(k+N)) * a) * a := by rw [mul_comm 2,pow_mul];ring
    _ ≤ P * (P * δ^(2*N)) := mul_le_mul h₂ h₁ ha hp
    _ = _ := by rw [mul_comm 2,pow_mul];ring

lemma test_decay (f : Test n) (g : ZeroTest n) {u : Events n}
    (hf : ∀ z, f z = g.val (z+u)) (h : Spacing (x+u) δ)
    (hm : δ = 1 ∨ ∃ y ∈ diagonals n, dist (x+u) y ≤ δ) (N k : ℕ) :
    (1+‖x‖)^(k+N) * ‖f x‖ ≤ cost N k f * δ^N := by
  apply balance h.pos (norm_nonneg _) (cost_pos N k f)
  · exact (flat_bound f g hf h hm (2*N)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (pow_nonneg h.pos.le _))
  have he := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (2*(k+N),0)) (k := 2*(k+N)) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at he
  exact he.trans (le_add_of_nonneg_left (Carriers.bound_nonneg _ _ _))

theorem translated_majorant {u : Events n} {z : ℂ} (hc : 0 ≤ C) (k : ℕ)
    (f : Test n) (g : ZeroTest n) (hf : ∀ y, f y = g.val (y+u))
    (h : ∀ δ, Spacing (x+u) δ → ‖z‖ ≤ C * ((1+‖x‖)/δ)^N) :
    ‖z * f x‖ ≤ (1+‖x‖)^(-(k:ℝ)) * (C * cost N k f) := by
  have hp := cost_pos N k f
  by_cases hx : Injective (x+u)
  · obtain ⟨δ,hδ,hm⟩ := pick hx
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (h δ hδ) (norm_nonneg _)).trans
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,div_pow]
    have hd := hδ.pos
    field_simp
    have he := test_decay f g hf hδ hm N k
    rw [pow_add] at he
    linear_combination C * he
  rw [hf,flat_value g (not_not.mp (mt off_diagonals.mp hx)),mul_zero,norm_zero]
  positivity

theorem Estimate.majorant (h : Estimate F C N) (hc : 0 ≤ C) (k : ℕ)
    (f : ZeroTest n) (x : Events n) :
    ‖F x * f.val x‖ ≤ (1+‖x‖)^(-(k:ℝ)) * (C * cost N k f.val) := by
  have he := translated_majorant (x := x) (u := 0) (z := F x) (N := N) hc k f.val f
    (by simp) (by simpa using! h x)
  exact he

end Separated

end TensorOS
