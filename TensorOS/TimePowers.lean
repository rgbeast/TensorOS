module

public import TensorOS.ComplexClocks

@[expose] public section

/-!
# Polynomial estimates on the entire ordered time tube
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
namespace Chronos
open Gaps Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}
variable {δ ε : ℝ} {i : Fin (n+1) → Index r}
  {z : Fin (n+1) → ℂ} {x : Events (n+1)}

def weight (δ : ℝ) (x : Events n) (z : Fin n → ℂ) := 1+‖x‖+‖z‖+δ⁻¹

def multiplier (d : ℕ) := 2 * (d.factorial:ℝ) * 10^(d+1)

lemma multiplier_pos (d : ℕ) : 0 < multiplier d := by
  have := Nat.factorial_pos d
  unfold multiplier
  positivity

lemma weight_one {x : Events n} {z : Fin n → ℂ} (hd : 0 < δ) : 1 ≤ weight δ x z := by
  unfold weight; linarith [norm_nonneg z,norm_nonneg x,inv_pos.mpr hd]

lemma weight_radius {x : Events n} {z : Fin n → ℂ} (_hd : 0 < δ) :
    size ‖x‖ (δ/4) ≤ 4*weight δ x z := by
  rw [size,inv_div,div_eq_mul_inv,weight]
  linarith [norm_nonneg x,norm_nonneg z]

lemma factor_bound (d : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) {v : ℂ}
    (hu : 1+‖v‖ ≤ 2*Z) (hv : 0 < v.re) (he : v.re⁻¹ ≤ 2*Z) :
    Newton.factor d v ≤ multiplier d * Z^(3*(d+1)) := by
  have h1 : 1 ≤ Z^3 := one_le_pow₀ hZ
  have h₂ : 2 + (1+‖v‖)^2/v.re ≤ 10*Z^3 := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ 2*Z^3 + (2*Z)^2*(2*Z) := by
        refine add_le_add (by linarith) (mul_le_mul (by gcongr) he (by positivity) (by positivity))
      _ = _ := by ring
  rw [Newton.factor,multiplier,pow_mul,mul_assoc _ (10^_),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)

lemma single_bound (hd : 0 < δ) (hu : δ ≤ 1) (hz : Margin δ z)
    (x : Events (n+1)) (d : ℕ) (j : Fin n) :
    Newton.factor d (gaps (δ/4) z j) ≤ multiplier d * weight δ x z ^ (3*(d+1)) := by
  have he : δ/2 ≤ (gaps (δ/4) z j).re := by
    rw [gaps,offset,inc,Complex.sub_re,Complex.sub_re,Complex.ofReal_re]
    linarith [hz j.castSucc j.succ Fin.castSucc_lt_succ]
  refine factor_bound _ (weight_one hd) ?_ (lt_of_lt_of_le (by positivity) he) ?_
  · have hb : ‖inc z j‖ ≤ ‖z‖+‖z‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
    have ht := norm_sub_le (inc z j) ((2*(δ/4):ℝ):ℂ)
    rw [Complex.norm_of_nonneg (by positivity)] at ht
    unfold gaps offset weight
    linarith [norm_nonneg x, inv_pos.mpr hd]
  · apply (inv_anti₀ (by positivity) he).trans
    rw [inv_div,div_eq_mul_inv,weight]
    linarith [norm_nonneg x,norm_nonneg z]

def Growth (G : Events n → (Fin n → ℂ) → ℂ) :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ x z (δ : ℝ), 0 < δ → δ ≤ 1 → Margin δ z →
    ‖G x z‖ ≤ C * weight δ x z ^ N

theorem combined_bound (H : OrderedDensity S A) (et : E1a S) (h : Uniform A i (Gaps.all n)) :
    Growth (combined A i) := by
  obtain ⟨C,b,d,hc,he⟩ := h
  have := multiplier_pos d
  refine ⟨C*4^b*multiplier d^n,b+3*(d+1)*n,by positivity,fun x z δ hd hu hz => ?_⟩
  have ha := admitted_quarter hd hu hz
  rw [combined_eq H et (Uniform.branches ⟨C,b,d,hc,he⟩ H) x ha]
  apply ((he _ ha.1 ha.2.1 x).bound _ ha.2.2).trans
  have hv := weight_one (x := x) (z := z) hd
  have hr := size_one (norm_nonneg x) ha.1
  calc
    _ ≤ C*(4*weight δ x z)^b * ∏ _ : Fin n, (multiplier d * weight δ x z ^ (3*(d+1))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (weight_radius hd) _) hc.le)
        (Finset.prod_le_prod₀ ?_ (fun j _ => single_bound hd hu hz x d j)) ?_ (by positivity)
      all_goals try apply Finset.prod_nonneg
      all_goals
        intro j _
        have ht : 0 < (gaps (δ/4) z j).re := ha.2.2 j
        unfold Newton.factor
        positivity
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,mul_pow,
        pow_add,pow_mul _ (3*(d+1))];ring

end Chronos

end TensorOS
