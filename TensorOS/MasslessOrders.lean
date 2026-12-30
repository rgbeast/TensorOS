module

public import TensorOS.MasslessLattice

@[expose] public section

/-!
# Joint sharpness in arity and separation for the point functions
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


namespace TensorOS.Gaussian

open scoped InnerProductSpace
open MeasureTheory
open Scalar (rank label)
open Separated
variable {n m : ℕ}

open Finset
variable {x : Events n} {δ : ℝ}

/-- Local version, on the smaller class of configurations separated
in the sup norm, with δ at most one. -/
def LocalOrder (p q e : ℕ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ (x : Events n) {δ : ℝ}, Spacing x δ →
    |value p x| ≤ C^n * (n.factorial:ℝ)^q * (δ⁻¹)^(n*e)

theorem necessary {p q e : ℕ} (g : LocalOrder p q e) :
    p ≤ 4*q ∧ p ≤ e := by
  obtain ⟨C,hc,h⟩ := g
  have hc' : 0 < C := zero_lt_one.trans_le hc
  constructor
  · by_contra! hp
    obtain ⟨n,x,hn,hx,ht⟩ := factorial_obstruction _ _ hp C hc
    exact ht.not_ge (by simpa using h hn x hx)
  by_contra! hp
  let K := C^2 * ((2:ℕ).factorial:ℝ)^q
  let w := K*8^p + 1
  have hk : 0 < K := by unfold K; positivity
  have hw : 1 ≤ w := le_add_of_nonneg_left (by positivity)
  have hw' := zero_lt_one.trans_le hw
  obtain ⟨x,hx,hb⟩ := near_pair w hw
  have ha : (w^2/8)^p ≤ K * w^(2*e) := by
    have ht := h (by decide : 0 < 2) x hx
    rw [value,abs_pow,inv_inv] at ht
    exact le_trans (pow_le_pow_left₀ (by positivity) (hb.trans (le_abs_self _)) _) ht
  rw [div_pow,← pow_mul,div_le_iff₀ (by positivity),mul_right_comm] at ha
  apply ha.not_gt
  calc
    _ < w * w^(2*e) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = w^(2*e+1) := (pow_succ' ..).symm
    _ ≤ _ := pow_le_pow_right₀ hw (by omega)

lemma one_power_bound {p e : ℕ} (h : p ≤ e) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u^(n*p) ≤ 1 + u^(n*e) := by
  rcases le_total u 1 with ha | ha
  · exact (pow_le_one₀ hu ha).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ ha (Nat.mul_le_mul_left n h)).trans (le_add_of_nonneg_left zero_le_one)

/-- Global version, with Euclidean separation and arbitrary δ. -/
theorem sufficient {p q e : ℕ} (h : p ≤ 4*q ∧ p ≤ e) (hn : 0 < n)
    (hδ : 0 < δ) (hs : Shell.EuclideanSep x δ) :
    |value p x| ≤ cost p q ^ n * (n.factorial:ℝ)^q * (1 + (δ⁻¹)^(n*e)) := by
  have hc : 0 < cost p q := zero_lt_one.trans_le (one_le_cost ..)
  exact (upper _ _ h.1 hn hδ hs).trans
    (mul_le_mul_of_nonneg_left (one_power_bound h.2 n _ (by positivity)) (by positivity))

theorem local_iff (p q e : ℕ) : LocalOrder p q e ↔ p ≤ 4*q ∧ p ≤ e := by
  refine ⟨necessary,fun h => ⟨cost p q,one_le_cost ..,?_⟩⟩
  intro n hn x δ hx
  have hc : 0 < cost p q := zero_lt_one.trans_le (one_le_cost ..)
  exact (upper _ _ h.1 hn hx.pos (Shell.of_spacing hx)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_inv₀ hx.pos).mpr hx.le_one) (Nat.mul_le_mul_left n h.2)) (by positivity))

end TensorOS.Gaussian
