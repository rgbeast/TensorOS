module

public import TensorOS.ProbeBounds

@[expose] public section

/-!
# Schwartz seminorms whose orders grow linearly with the arity

The seminorm is a finite supremum on the original zero-diagonal
test space. Its definition agrees with the arity-linear convention
used by the scalar OSReconstruction package in three spatial dimensions.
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
variable {δ R : ℝ} {p s : ℕ} {L : Set (Index r)}

def aritySeminorm (n s : ℕ) : Seminorm ℝ (Test n) :=
  (Finset.Iic (n*s,n*s)).sup (schwartzSeminormFamily ℝ (Events n) ℂ)

/-- An OS II arity-linear estimate on words drawn from a fixed set
of component labels. Normalization at arity zero is separate. -/
structure LinearGrowth (S : Distributions r) (L : Set (Index r)) (s : ℕ)
    (α β γ : ℝ) : Prop where
  alpha : 0 < α
  beta : 0 < β
  bound : ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ L) →
    ∀ f : ZeroTest n, ‖S i f‖ ≤ α * β^n * (n.factorial:ℝ)^γ * aritySeminorm n s f.val

namespace Atom

def scale (R : ℝ) (s p : ℕ) := 5*R*((s:ℝ)+1)^p
def ceiling (R : ℝ) (s p n : ℕ) := scale R s p * (n:ℝ)^(p+1)

lemma scale_ge (hr : 1 ≤ R) (s p : ℕ) : 5*R ≤ scale R s p :=
  le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg s)))

lemma ceiling_ge (hn : 0 < n) (hr : 1 ≤ R) (s p : ℕ) : n*(5*R) ≤ ceiling R s p n := by
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [mul_comm,ceiling]
  have hp : (n:ℝ) ≤ (n:ℝ)^(p+1) := by
    simpa using pow_le_pow_right₀ he (Nat.succ_pos p)
  exact mul_le_mul (scale_ge hr _ _) hp (by positivity)
    ((by positivity : (0:ℝ) ≤ 5*R).trans (scale_ge hr _ _))

lemma rate_le (hn : 0 < n) (hr : 1 ≤ R) (s p : ℕ) :
    n * (R * (((n*s:ℕ):ℝ)+1)^p) ≤ ceiling R s p n := by
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : ((n*s:ℕ):ℝ)+1 ≤ n*((s:ℝ)+1) := by push_cast; linarith
  calc
    _ ≤ n * (5*R*(n*((s:ℝ)+1))^p) := by gcongr; linarith
    _ = _ := by rw [ceiling,scale,mul_pow,pow_succ]; ring

lemma probe_order {a : Fin n → Atom r δ} (ha : ∀ i, a i ∈ probes L δ R p)
    (hn : 0 < n) (hr : 1 ≤ R) (hd : 0 < δ) (hδ : δ ≤ R) {t : Fin n → ℝ}
    (ht : Safe δ t) (hb : ∀ i, t i ≤ n*(2*δ+2))
    {k j : ℕ} (hk : k ≤ n*s) (hj : j ≤ n*s) :
    SchwartzMap.seminorm ℝ k j (joint a t) ≤ R^n * ceiling R s p n ^ (2*(n*s)) := by
  have hz := ceiling_ge hn hr s p
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw : 1 ≤ ceiling R s p n := le_trans (by nlinarith) hz
  apply SchwartzMap.seminorm_le_bound ℝ _ _ _ (by positivity)
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ j (tensor a t) x‖ ≤ _
  by_cases hx : x ∈ tsupport (tensor a t)
  · have hx' := (tensor_radius ha hn hr hd hδ ht hb hx).trans hz
    have hf := tensor_cap ha t (n*s) j hj x
    calc
      _ ≤ ceiling R s p n ^ k * (R^n * ceiling R s p n ^ j) := by
        apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx' k) hf
          (norm_nonneg _) (by positivity)).trans
        have := rate_le hn hr s p
        gcongr
      _ = R^n * ceiling R s p n ^ (k+j) := by rw [pow_add,mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega)) (by positivity)
  have hu : x ∉ tsupport (iteratedFDeriv ℝ j (tensor a t)) :=
    fun hz => hx (tsupport_iteratedFDeriv_subset j hz)
  rw [image_eq_zero_of_notMem_tsupport hu,norm_zero,mul_zero]
  positivity

theorem probe_seminorm {a : Fin n → Atom r δ} (ha : ∀ i, a i ∈ probes L δ R p)
    (hn : 0 < n) (hr : 1 ≤ R) (hd : 0 < δ) (hδ : δ ≤ R) {t : Fin n → ℝ}
    (ht : Safe δ t) (hb : ∀ i, t i ≤ n*(2*δ+2)) (s : ℕ) :
    aritySeminorm n s (joint a t) ≤ R^n * ceiling R s p n ^ (2*(n*s)) := by
  have hw := (show (0:ℝ) ≤ n*(5*R) by positivity).trans (ceiling_ge hn hr s p)
  apply Seminorm.finset_sup_apply_le (by positivity)
  rintro ⟨k,j⟩ h
  exact probe_order ha hn hr hd hδ ht hb (Finset.mem_Iic.mp h).1 (Finset.mem_Iic.mp h).2

end Atom

end TensorOS
