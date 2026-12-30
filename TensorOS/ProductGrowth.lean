module

public import TensorOS.LinearOrders

@[expose] public section

/-!
# From OS II growth to the real input for the reflection recursion

The Gevrey scale enters only through a logarithm. The resulting
exponent depends on the fixed derivative orders, independently of
the size or location of the individual compact probes.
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
open Gaps
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {δ R α β γ : ℝ} {p s : ℕ} {L : Set (Index r)} {S : Distributions r}

namespace Atom

def base (α β R : ℝ) (s p : ℕ) := max 1 α * β * R * scale R s p ^ (2*s)
def exponent (γ : ℝ) (s p : ℕ) := ⌈γ⌉₊ + (p+1)*(2*s)

lemma base_pos (α : ℝ) (hβ : 0 < β) (hR : 0 < R) (s p : ℕ) :
    0 < base α β R s p := by unfold base scale; positivity

lemma factorial_power (n : ℕ) (γ : ℝ) :
    (n.factorial:ℝ)^γ ≤ ((n:ℝ)^n)^⌈γ⌉₊ := by
  have h1 : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h₂ := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil γ)
  rw [Real.rpow_natCast] at h₂
  exact h₂.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le_pow n) _)

lemma growth_arithmetic (hn : 0 < n) (hβ : 0 < β) (hR : 1 ≤ R)
    (γ : ℝ) (s p : ℕ) :
    α * β^n * (n.factorial:ℝ)^γ * (R^n * ceiling R s p n ^ (2*(n*s))) ≤
      Real.exp (n * (Real.log (base α β R s p) + exponent γ s p * Real.log n)) := by
  have ha : α ≤ (max 1 α)^n := (le_max_right _ _).trans
    (le_self_pow₀ (le_max_left _ _) (Nat.ne_of_gt hn))
  have hC : 0 < ceiling R s p n := by unfold ceiling scale; positivity
  have hF := factorial_power n γ
  rw [Real.exp_nat_mul,Real.exp_add,Real.exp_log (base_pos α hβ (by positivity) _ _),
    Real.exp_nat_mul,Real.exp_log (by positivity : 0 < (n:ℝ))]
  calc
    _ ≤ (max 1 α)^n * β^n * ((n:ℝ)^n)^⌈γ⌉₊ * (R^n * ceiling R s p n ^ (2*(n*s))) := by
      gcongr
    _ = _ := by
      unfold ceiling base exponent
      simp only [mul_pow,← pow_mul]
      ring

end Atom

theorem LinearGrowth.products (h : LinearGrowth S L s α β γ) (hr : 1 ≤ R)
    (hd : 0 < δ) (hδ : δ ≤ R) (p : ℕ) :
    Atom.RealGrowth S (Atom.probes L δ R p) (Real.log (Atom.base α β R s p)) (Atom.exponent γ s p) := by
  intro n hn a ha x hx hb
  rw [Atom.value_safe S a x hx]
  apply (h.bound hn _ (fun i => (ha i).1) _).trans
  apply le_trans _ (Atom.growth_arithmetic hn h.beta hr γ s p)
  exact mul_le_mul_of_nonneg_left (Atom.probe_seminorm ha hn hr hd hδ hx hb s)
    (by have := h.alpha; have := h.beta; positivity)

theorem LinearGrowth.joint_times {ι : Type} [Fintype ι] (h : LinearGrowth S L s α β γ)
    (et : E1a S) (e : E2 S) (hr : 1 ≤ R) (hd : 0 < δ) (hδ : δ ≤ R)
    (hn : 0 < n) (q : Marks ι n) (a : Fin n → Atom r δ)
    (ha : ∀ i, a i ∈ Atom.probes L δ R p) :
    let C := Real.log (Atom.base α β R s p)
    let b := Atom.exponent γ s p
    let k := Fintype.card ι
    Newton.JointBranch (Atom.scheduled S q a) (Newton.joint (Atom.scheduled S q a))
      (Balance.constant C b n k * 6^Balance.degree b n k) (Balance.degree b n k) :=
  Atom.joint_times e et hd (Atom.probes_stable L δ R p) (h.products hr hd hδ p) hn q a ha

end TensorOS
