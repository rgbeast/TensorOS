module

public import TensorOS.GreedyNodes

@[expose] public section

/-!
# Finite rational interpolation and the Takenaka–Malmquist coefficient stencil
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Hardy
open Finset Metric
variable {m n k j : ℕ} {x y R : ℝ} {z : ℂ}
open scoped Classical

def adjust (m : ℕ) (z : ℂ) := (1-a m*a m)/(1-a m*z)

def basis (m : ℕ) (z : ℂ) := product m z * adjust m z

def divided (f : ℕ → ℂ) : ℕ → ℕ → ℂ :=
  Nat.rec (motive := fun _ => ℕ → ℂ) f (fun m g k =>
    ((1-a m*a k)*g k - (1-a m*a m)*g m)/(a k - a m))

def coeff (m : ℕ) (f : ℕ → ℂ) := divided f m m

def weight (m j : ℕ) := coeff m (fun k => if j = k then 1 else 0)

lemma den_pos (m : ℕ) (hz : ‖z‖ ≤ 1) : 1-a m*z ≠ 0 := den_ne (node_mem m) hz

lemma divided_zero (f : ℕ → ℂ) : divided f 0 = f := rfl

lemma divided_succ (f : ℕ → ℂ) (m k : ℕ) :
    divided f (m+1) k = ((1-a m*a k)*divided f m k - (1-a m*a m)*divided f m m)/(a k - a m) :=
  rfl

lemma product_succ (m : ℕ) (z : ℂ) : product (m+1) z = product m z * factor (node m) z :=
  prod_range_succ _ _

lemma basis_self (m : ℕ) : basis m (a m) = product m (a m) := by
  rw [basis,adjust,div_self (den_pos _ (inside m)),mul_one]

lemma basis_zero (h : j < m) : basis m (a j) = 0 := by
  have he : product m (a j) = 0 := prod_eq_zero (mem_range.mpr h) (by simp [factor,a])
  rw [basis,he,zero_mul]

lemma expand (f : ℕ → ℂ) {m k : ℕ} (h : m ≤ k) :
    f k = (∑ j ∈ range m, basis j (a k) * coeff j f) + product m (a k) * divided f m k := by
  induction m with
  | zero => simp [divided_zero,product]
  | succ m ih =>
    rw [ih (Nat.le_of_succ_le h),sum_range_succ,product_succ,divided_succ,coeff,basis,adjust]
    have he := sub_ne_zero.mpr (a_ne (show m < k from h))
    have hn := den_pos m (inside k)
    change _ = _ + _ * ((a k-a m)/(1-a m*a k)) * _
    field_simp
    ring

theorem interpolate (f : ℕ → ℂ) (k : ℕ) :
    (∑ j ∈ range (k+1), basis j (a k) * coeff j f) = f k := by
  rw [sum_range_succ,basis_self]
  exact (expand f (le_refl k)).symm

lemma divided_real (f : ℕ → ℂ) (hf : ∀ k, conj (f k) = f k) (m k : ℕ) :
    conj (divided f m k) = divided f m k := by
  induction m generalizing k with
  | zero => exact hf k
  | succ m ih =>
    simp only [divided_succ,map_div₀,map_mul,map_sub,map_one,ih,a,Complex.conj_ofReal]

lemma weight_real (m j : ℕ) : conj (weight m j) = weight m j :=
  divided_real _ (fun k => by simp [apply_ite conj]) _ _

lemma divided_stencil (f : ℕ → ℂ) {m k n : ℕ} (hm : m ≤ k) (hk : k < n) :
    divided f m k = ∑ j ∈ range n, divided (fun i => if j = i then 1 else 0) m k * f j := by
  induction m generalizing k with
  | zero => simp [divided_zero,ite_mul,hk]
  | succ m ih =>
    have hl := Nat.le_of_succ_le hm
    rw [divided_succ,ih hl hk,ih le_rfl (hl.trans_lt hk),mul_sum,mul_sum,← sum_sub_distrib,
      Finset.sum_div]
    exact sum_congr rfl fun j _ => by rw [divided_succ];ring

theorem coeff_eq (f : ℕ → ℂ) (m : ℕ) :
    coeff m f = ∑ j ∈ range (m+1), weight m j * f j :=
  divided_stencil f le_rfl (Nat.lt_succ_self _)

lemma weight_zero (h : m < j) : weight m j = 0 := by
  rw [weight,coeff_eq]
  apply sum_eq_zero
  intro i hi
  have hij : j ≠ i := ((Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt h).ne'
  rw [ite_eq_right hij,mul_zero]

lemma inverse (k j : ℕ) :
    (∑ m ∈ range (k+1), basis m (a k) * weight m j) = if j = k then 1 else 0 :=
  interpolate _ k

end Hardy

end TensorOS
