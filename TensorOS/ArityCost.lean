module

public import TensorOS.ProductGrowth
public import TensorOS.Vacuum

@[expose] public section

/-!
# Uniform OS II estimates up to a given arity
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
open scoped ContDiff
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s m k N M : ℕ}
  {α β γ R B C D L h : ℝ}

def Radius {X : Type} [NormedAddCommGroup X] (f : X → ℂ) (R : ℝ) :=
  ∀ x ∈ tsupport f, ‖x‖ ≤ R

lemma Cap.weaken {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ}
    (hf : Cap f B L N) (hl : 0 ≤ L) (hb : B ≤ C) (hd : L ≤ D) (hn : M ≤ N) :
    Cap f C D M := by
  have h0 := (norm_nonneg _).trans (hf 0 (Nat.zero_le _) 0)
  simp only [pow_zero,mul_one] at h0
  have := h0.trans hb
  intro j hj x
  exact (hf _ (hj.trans hn) _).trans (by gcongr)

lemma Cap.value {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ}
    (hf : Cap f B L N) (x : X) : ‖f x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hf 0 (Nat.zero_le _) x

lemma Cap.nonneg {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ}
    (hf : Cap f B L N) : 0 ≤ B := (norm_nonneg _).trans (hf.value 0)

namespace Oscillation

def cost (α β γ R D : ℝ) (s k : ℕ) :=
  max 1 α * max 1 β * (k:ℝ)^⌈γ⌉₊ * (R*D)^s

lemma cost_one (hk : 0 < k) (hr : 1 ≤ R) (hd : 1 ≤ D) (s : ℕ) (α β γ : ℝ) :
    1 ≤ cost α β γ R D s k :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (le_max_left _ _) (le_max_left _ _)) (one_le_pow₀ (by exact_mod_cast hk)))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hr hd))

lemma seminorm {f : Test m} (radius : Radius f R) (cap : Cap f B D (k*s))
    (hm : m ≤ k) (hr : 1 ≤ R) (hd : 1 ≤ D) :
    aritySeminorm m s f ≤ B * ((R*D)^s)^k := by
  have hb := cap.nonneg
  rw [← pow_mul,mul_pow]
  apply Seminorm.finset_sup_apply_le (by positivity)
  rintro ⟨a,b⟩ hab
  have ha : a ≤ k*s := (Finset.mem_Iic.mp hab).1.trans (Nat.mul_le_mul_right s hm)
  have hb' : b ≤ k*s := (Finset.mem_Iic.mp hab).2.trans (Nat.mul_le_mul_right s hm)
  apply SchwartzMap.seminorm_le_bound ℝ _ _ _ (by positivity)
  intro x
  by_cases hx : x ∈ tsupport ⇑f
  · have hm := radius _ hx
    have ht := cap b hb' x
    rw [Nat.mul_comm s k,mul_left_comm B]
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hm a).trans
      (pow_le_pow_right₀ hr ha)) (ht.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hd hb') hb)) (norm_nonneg _) (by positivity)
  have hn : x ∉ tsupport (iteratedFDeriv ℝ b f) :=
    fun h => hx (tsupport_iteratedFDeriv_subset b h)
  rw [image_eq_zero_of_notMem_tsupport hn,norm_zero,mul_zero]
  positivity

end Oscillation
open TensorOS.Oscillation

/-- Finite restriction of a Schwartz bound. No constant is shared between windows. -/
structure WindowGrowth (S : Distributions r) (Λ : Set (Index r)) (K s : ℕ)
    (α β γ : ℝ) : Prop where
  alpha : 0 < α
  beta : 0 < β
  bound : ∀ {m : ℕ}, m ≤ K → 0 < m → ∀ i : Fin m → Index r, (∀ j, i j ∈ Λ) →
    ∀ f : ZeroTest m, ‖S i f‖ ≤ α * β^m * (m.factorial:ℝ)^γ * aritySeminorm m s f.val

theorem LinearGrowth.window (h : LinearGrowth S Λ s α β γ) (K : ℕ) :
    WindowGrowth S Λ K s α β γ :=
  ⟨h.alpha,h.beta,fun {_} _ hm => h.bound hm⟩

theorem WindowGrowth.local_bound (g : WindowGrowth S Λ k s α β γ) (unit : Normalized S)
    (hk : 0 < k) (hm : m ≤ k) (i : Fin m → Index r) (hi : ∀ j, i j ∈ Λ)
    {f : ZeroTest m} (radius : Radius f.val R) (cap : Cap f.val B D (k*s))
    (hr : 1 ≤ R) (hd : 1 ≤ D) : ‖S i f‖ ≤ B * cost α β γ R D s k ^ k := by
  have hb := cap.nonneg
  obtain rfl | hm' := Nat.eq_zero_or_pos m
  · rw [unit]
    exact (cap.value 0).trans (le_mul_of_one_le_right hb
      (one_le_pow₀ (cost_one hk hr hd _ _ _ _)))
  have hβ := g.beta
  have hα := g.alpha
  have ha : α ≤ (max 1 α)^k := (le_max_right _ _).trans
    (le_self_pow₀ (le_max_left _ _) (Nat.ne_of_gt hk))
  have he : β^m ≤ (max 1 β)^k := (pow_le_pow_left₀ hβ.le (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hm)
  have hf : (m.factorial:ℝ)^γ ≤ ((k:ℝ)^⌈γ⌉₊)^k := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact (Atom.factorial_power m γ).trans (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) m).trans
        (pow_le_pow_right₀ this hm)) _)
  apply (g.bound hm hm' i hi f).trans
  have hs := Oscillation.seminorm radius cap hm hr hd
  unfold cost
  rw [mul_pow,mul_pow,mul_pow,mul_left_comm B]
  gcongr

end TensorOS
