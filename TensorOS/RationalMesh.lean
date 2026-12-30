module

public import TensorOS.IntegerGrowth

@[expose] public section

/-!
# Finite rational meshes approaching every real target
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

namespace RealDiagonal.Mesh
open Gaps

variable {n : ℕ}

/-- The common denominator at level `k` is `k+1`. -/
def q (k : ℕ) : ℝ := k + 1

lemma q_pos (k : ℕ) : 0 < q k := by unfold q; positivity

lemma q_limit : Tendsto q atTop atTop :=
  Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

def nodes (k : ℕ) : Set ℝ :=
  (fun a : ℤ => (a : ℝ) / q k) '' Icc (-((k:ℤ)+1)^2) (((k:ℤ)+1)^2)

/-- The safety inequalities and `0 < δ ≤ 1` are already part of `Target`. -/
def level (k n : ℕ) : Set (Target n) :=
  {t | (∀ j μ, x t j μ ∈ nodes k) ∧ spacing t ∈ nodes k}

lemma nodes_finite (k : ℕ) : (nodes k).Finite := (finite_Icc _ _).image _

theorem level_finite (k n : ℕ) : (level k n).Finite := by
  have ht : {v : Fin 4 → ℝ | ∀ μ, v μ ∈ nodes k}.Finite :=
    Set.Finite.pi' (fun _ => nodes_finite k)
  have hx : {y : Events n | ∀ j μ, y j μ ∈ nodes k}.Finite :=
    Set.Finite.pi' (fun _ => ht)
  exact (hx.prod (nodes_finite k)).preimage (f := @Subtype.val _ _)
    Subtype.val_injective.injOn

def snap (k : ℕ) (u : ℝ) := (⌊q k * u⌋ : ℝ) / q k

lemma snap_le (k : ℕ) (u : ℝ) : snap k u ≤ u := by
  rw [snap,div_le_iff₀ (q_pos k),mul_comm u]
  exact Int.floor_le _

lemma snap_limit (u : ℝ) : Tendsto (fun k => snap k u) atTop (𝓝 u) := by
  have hl : Tendsto (fun k => u - 1 / q k) atTop (𝓝 u) := by
    simpa only [q,sub_zero] using (tendsto_const_nhds (x := u)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_
    (fun k => snap_le k u)
  intro k
  change u - 1 / q k ≤ (⌊q k * u⌋ : ℝ) / q k
  rw [le_div_iff₀ (q_pos k),sub_mul,div_mul_cancel₀ _ (q_pos k).ne']
  linarith [Int.lt_floor_add_one (q k * u)]

lemma snap_mem (u : ℝ) : ∀ᶠ k in atTop, snap k u ∈ nodes k := by
  filter_upwards [q_limit.eventually (eventually_ge_atTop (|u| + 1))] with k hk
  have h := q_pos k
  have lo : -q k ≤ u := by linarith [neg_le_abs u]
  have hi : u ≤ q k := by linarith [le_abs_self u]
  refine ⟨⌊q k * u⌋,⟨Int.le_floor.mpr ?_,?_⟩,rfl⟩
  · push_cast
    change -(q k)^2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left lo h.le]
  · have hz : (⌊q k * u⌋:ℝ) ≤ (q k)^2 :=
      (Int.floor_le _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hi h.le)
    unfold q at hz ⊢
    exact_mod_cast hz

/-- Rounding all entries *down*, including the separation, preserves the
weak inequalities even on a wall of the safe region. -/
lemma snap_safe {y : Fin n → ℝ} {d : ℝ} (h : Safe d y) (k : ℕ) :
    Safe (snap k d) (fun j => snap k (y j)) := by
  have hp := q_pos k
  constructor
  · intro j
    apply div_le_div_of_nonneg_right _ hp.le
    exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_left (h.1 j) hp.le)
  intro i j hij
  have hz : ⌊q k * y i⌋ + 2 * ⌊q k * d⌋ ≤ ⌊q k * y j⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le (q k * y i),Int.floor_le (q k * d),
      mul_le_mul_of_nonneg_left (h.2 i j hij) hp.le]
  unfold snap
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  exact_mod_cast hz

end RealDiagonal.Mesh

end TensorOS
