module

public import TensorOS.TimeNorm

@[expose] public section

/-!
# When exponential decay survives a varying test vector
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


namespace TensorOS.Decay

open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : ℕ → H →L[ℂ] H} {d b c : ℝ} {v w : H} {a : ℕ → H}

/-- Squared norms of a sequence of operators are decreasing and log-convex.
The maps may have a common kernel. -/
structure Laws (R : ℕ → H →L[ℂ] H) : Prop where
  decreasing : ∀ v, Antitone (fun k => ‖R k v‖^2)
  convex : ∀ v k, (‖R (k+1) v‖^2)^2 ≤ ‖R k v‖^2 * ‖R (k+2) v‖^2

def Steps (R : ℕ → H →L[ℂ] H) (d : ℝ) (v : H) :=
  ∀ k, ‖R (k+1) v‖^2 ≤ d * ‖R k v‖^2

def Rate (R : ℕ → H →L[ℂ] H) (d : ℝ) (a : ℕ → H) :=
  ∀ b : ℝ, d < b → ∃ᶠ k in atTop, ‖R k (a k)‖^2 ≤ b^k

theorem Steps.bound (h : Steps R d v) (hd : 0 < d) (k : ℕ) :
    ‖R k v‖^2 ≤ d^k * ‖R 0 v‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' d k,mul_assoc]
    exact (h k).trans (mul_le_mul_of_nonneg_left ih hd.le)

lemma geometric (hd : 0 < d) (hb : d < b) (C : ℝ) (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, C * k^m * d^k ≤ b^k := by
  have hbpos := hd.trans hb
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt m ((one_lt_div hd).mpr hb)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with k hk
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,
    le_div_iff₀ (by positivity)] at hk
  exact hk

theorem Steps.eventually_le (h : Steps R d v) (hd : 0 < d) (hb : d < b) :
    ∀ᶠ k : ℕ in atTop, ‖R k v‖^2 ≤ b^k := by
  filter_upwards [geometric hd hb (‖R 0 v‖^2) 0] with k hk
  rw [pow_zero,mul_one,mul_comm] at hk
  exact (h.bound hd k).trans hk

lemma Laws.lower (h : Laws R) {j : ℕ} (hb : 0 < b) (hp : 0 < ‖R j v‖^2)
    (hu : b * ‖R j v‖^2 ≤ ‖R (j+1) v‖^2) (k : ℕ) : ‖R j v‖^2 * b^k ≤ ‖R k v‖^2 := by
  have hh (l : ℕ) : 0 < ‖R (j+l) v‖^2 ∧
      b * ‖R (j+l) v‖^2 ≤ ‖R (j+l+1) v‖^2 := by
    induction l with
    | zero => exact ⟨hp,hu⟩
    | succ l ih =>
      rw [← Nat.add_assoc]
      refine ⟨(mul_pos hb ih.1).trans_le ih.2,?_⟩
      apply le_of_mul_le_mul_left _ ih.1
      rw [mul_left_comm,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih.2 (sq_nonneg _)).trans (by
        rw [← sq]; exact h.convex v (j+l))
  refine le_trans ?_ (h.decreasing v (Nat.le_add_left k j))
  change ‖R j v‖^2 * b^k ≤ ‖R (j+k) v‖^2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' b k,mul_left_comm,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih hb.le).trans (hh k).2

/-- The strict failure of one inequality gives a uniform lower exponential
bound near the offending vector. This permits simultaneous changes of lag
and vector. -/
theorem Laws.of_rate (h : Laws R) (hd : 0 < d) (ht : Tendsto a atTop (𝓝 v))
    (hr : Rate R d a) : Steps R d v := by
  intro j
  by_contra! bad
  have hp : 0 < ‖R j v‖^2 := by
    by_contra! hz
    rw [le_antisymm hz (sq_nonneg _),mul_zero] at bad
    exact bad.not_ge ((h.decreasing v (Nat.le_succ j)).trans hz)
  obtain ⟨b,hb,hu⟩ := exists_between ((lt_div_iff₀ hp).mpr bad)
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hs := (lt_div_iff₀ hp).mp hu
  have h₀ := (((R j).continuous.tendsto _).comp ht).norm.pow 2
  have h₁ := (((R (j+1)).continuous.tendsto _).comp ht).norm.pow 2
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hp
  have hh := ((h₀.const_mul b).eventually_lt h₁ hs).and (h₀.eventually (lt_mem_nhds hδ'))
  obtain ⟨k,hk,⟨hk₁,hk₂⟩,hsmall⟩ :=
    ((hr c hc).and_eventually (hh.and (geometric (hd.trans hc) hc' (2/δ) 0))).exists
  have hl := h.lower (hd.trans hb) (hδ.trans hk₂) hk₁.le k
  rw [pow_zero,mul_one] at hsmall
  apply (show δ * b^k < ‖R j (a k)‖^2 * b^k from
    mul_lt_mul_of_pos_right hk₂ (pow_pos (hd.trans hb) _)).not_ge
  refine (hl.trans hk).trans ?_
  calc
    _ ≤ 2 * c^k := by linarith [pow_pos (hd.trans hc) k]
    _ = δ * (2/δ * c^k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hδ.le

end TensorOS.Decay
