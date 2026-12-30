module

public import TensorOS.CoreDomain
public import TensorOS.ExactShell

@[expose] public section

/-!
# Finite linear changes of field labels preserve channel growth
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


namespace TensorOS.Shell

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}
variable {A : Schwinger r} {S : Distributions r}

open CompactOS
variable {J I : Type}

/-- The word labels need no prescribed rotation or reflection action. -/
abbrev Forms (J : Type) := ∀ n, (Fin n → J) → CoreForm n

def Channels (M : Forms J) :=
  ∃ (C : J → ℝ) (p : J → ℕ), (∀ j, 1 ≤ C j) ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → J, ∀ {δ : ℝ}, 0 < δ →
    ∀ f : CoreTest n, (∀ y, f.val y ≠ 0 → EuclideanSep y δ) →
      ‖M n i f‖ ≤ (∏ j, C (i j)) * (n.factorial:ℝ)^2 *
        (1 + (δ⁻¹)^(∑ j, p (i j))) * ∫ y, ‖f.val y‖

theorem core_iff : Channels (fun _ => restrict S) ↔ ChannelShell S := by
  constructor <;> rintro ⟨C,p,hc,h⟩ <;> refine ⟨C,p,hc,?_⟩
  · intro n hn i δ hd f hf hs
    have hv : tsupport ⇑f.val ⊆ clear n := by
      intro x hx a b he
      by_contra hab
      have hu : tsupport ⇑f.val ⊆ {y | δ^2 ≤ ∑ k, (y a k - y b k)^2} :=
        closure_minimal (fun _ hy => hs _ hy a b hab)
          (isClosed_le continuous_const (by fun_prop))
      have ht : δ^2 ≤ ∑ k, (x a k - x b k)^2 := hu hx
      simp [he] at ht
      exact hd.ne' ht
    exact h hn i hd ⟨f.val,hf,hv⟩ hs
  intro n hn i δ hd f hs
  exact h hn i hd (includeTest n f) f.property.1 hs

/-- The number of terms may depend on the label. The same list of
coefficients is used at every occurrence, with no dependence on arity. -/
structure Mixing (I J : Type) where
  terms : I → Type
  [finite : ∀ i, Fintype (terms i)]
  atom : ∀ i, terms i → J
  weight : ∀ i, terms i → ℂ

attribute [instance] Mixing.finite

def Mixing.apply (u : Mixing I J) (M : Forms J) : Forms I :=
  fun n i => ∑ a : (k : Fin n) → u.terms (i k),
    (∏ k, u.weight (i k) (a k)) • M n (fun k => u.atom (i k) (a k))

lemma exponent_bound {a b : ℕ} (hab : a ≤ b) (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    1 + (δ⁻¹)^a ≤ (2:ℝ)^n * (1 + (δ⁻¹)^b) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    hn.ne') (by positivity))
  rcases le_total δ⁻¹ 1 with h | h
  · have ha := pow_le_one₀ (by positivity : 0 ≤ δ⁻¹) h (n := a)
    linarith [show 0 ≤ (δ⁻¹)^b by positivity]
  linarith [pow_le_pow_right₀ h hab,show 0 ≤ (δ⁻¹)^b by positivity]

theorem Channels.mix {M : Forms J} (h : Channels M) (u : Mixing I J) :
    Channels (u.apply M) := by
  obtain ⟨C,p,hc,g⟩ := h
  have hc' (j : J) := zero_le_one.trans (hc j)
  let q (i : I) := Finset.univ.sup (fun a => p (u.atom i a))
  let d (i : I) (a : u.terms i) := ‖u.weight i a‖ * C (u.atom i a)
  have hd (i : I) (a : u.terms i) : 0 ≤ d i a := mul_nonneg (norm_nonneg _) (hc' _)
  refine ⟨fun i => max 1 (2*∑ a, d i a),q,fun _ => le_max_left ..,?_⟩
  intro n hn i δ hδ f hs
  let L := (1 + (δ⁻¹)^(∑ k, q (i k)))
  have hl : 0 < L := by unfold L; positivity
  have hf : 0 ≤ ∫ y, ‖f.val y‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hp := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun k => 2*∑ a, d (i k) a)
    (fun k _ => mul_nonneg zero_le_two (Finset.sum_nonneg (fun _ _ => hd _ _)))
    (fun k _ => le_max_right (1:ℝ) _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (by positivity)) hl.le) hf)
  simp only [Mixing.apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply (norm_sum_le _ _).trans
  rw [Finset.prod_mul_distrib,Fintype.prod_sum (fun k a => d (i k) a),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  let j k := u.atom (i k) (a k)
  have hq : ∑ k, p (j k) ≤ ∑ k, q (i k) :=
    Finset.sum_le_sum fun k _ => Finset.le_sup (f := fun a => p (u.atom (i k) a))
      (Finset.mem_univ (a k))
  rw [norm_mul,norm_prod]
  apply (mul_le_mul_of_nonneg_left (g hn j hδ f hs) (by positivity)).trans
  have he := exponent_bound hq hn hδ
  have hprod : 0 ≤ ∏ k, C (j k) := Finset.prod_nonneg fun _ _ => hc' _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (∏ k, C (j k)) * (n.factorial:ℝ)^2)) hf)
    (by positivity)).trans_eq
  simp only [d,Finset.prod_mul_distrib,j,L]
  ring

end TensorOS.Shell
