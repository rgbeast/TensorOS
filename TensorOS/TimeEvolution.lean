module

public import TensorOS.DiscretePackets
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-!
# Intrinsic time translation on the reflection Hilbert space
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


namespace TensorOS.E2

open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ} (e : E2 S) (et : E1a S)

include et in
/-- Neither a growth assumption across orders nor a Minkowski
boundary enters the construction. The extension must respect null
combinations of packets of different lengths and tensor components. -/
theorem time_extension (hs : 0 ≤ s) : ∃ T : e.Space →L[ℂ] e.Space,
    (∀ a : Packet r, T (e.vector a) = e.vector (a.later s hs)) ∧
    ∀ v, ‖T v‖ ≤ ‖v‖ := by
  let x (a : Packet r) (k : ℕ) := e.vector (a.later (k*s) (by positivity))
  have hg (a b : Packet r) (j k : ℕ) :
      ⟪x a j,x b k⟫_ℂ = gap S a b (j*s+k*s) := by
    rw [gap_eq S _ _ (by positivity)]
    exact (e.gram _ _).trans (a.combine_time b et _ _ _ _)
  have hbal (a b : Packet r) (k : ℕ) :
      ⟪x a (k+1),x b (k+1)⟫_ℂ = ⟪x a k,x b (k+2)⟫_ℂ := by
    rw [hg,hg]
    push_cast
    ring_nf
  have hx (a : Packet r) : x a 0 = e.vector a := by simp [x,Packet.later_zero]
  have hb (a : Packet r) (k : ℕ) : ‖x a k‖^2 ≤ (1:ℝ)^k * ‖x a 0‖^2 := by
    rw [one_pow,one_mul,← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ),hg,hx,e.gram]
    have ht : 0 ≤ (k:ℝ)*s+k*s := by positivity
    rcases ht.eq_or_lt with hh | hh
    · rw [← hh,gap_zero]
    exact (Complex.re_le_norm _).trans (e.gap_diagonal et a hh)
  let L (k : ℕ) := Finsupp.linearCombination ℂ (fun a => x a k)
  have hd : DenseRange (L 0) := by
    change Dense (LinearMap.range (L 0) : Set e.Space)
    unfold L
    rw [Finsupp.range_linearCombination]
    simp only [hx]
    exact e.reflectionSpace.total
  have hu (c : Packet r →₀ ℂ) : ‖L 1 c‖ ≤ 1 * ‖L 0 c‖ := by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have h := Hankel.combination x one_pos hbal hb c.support c
    rw [one_mul] at h
    exact h
  refine ⟨(L 1).extendOfNorm (L 0),fun a => ?_,fun v => ?_⟩
  · have h := LinearMap.extendOfNorm_eq hd ⟨1,hu⟩ (Finsupp.single a 1)
    have hk : x a 1 = e.vector (a.later s hs) := by simp [x]
    simpa only [L,Finsupp.linearCombination_single,one_smul,hx,hk] using! h
  simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le hd 1 hu v

def heat (et : E1a S) (s : ℝ) : e.Space →L[ℂ] e.Space :=
  (e.time_extension et (le_max_right s 0)).choose

theorem heat_vector (a : Packet r) (hs : 0 ≤ s) :
    e.heat et s (e.vector a) = e.vector (a.later s hs) := by
  have hh := (e.time_extension et (le_max_right s 0)).choose_spec.1 a
  exact hh.trans (by simp only [max_eq_left hs])

theorem heat_bound (s : ℝ) (v : e.Space) : ‖e.heat et s v‖ ≤ ‖v‖ :=
  (e.time_extension et (le_max_right s 0)).choose_spec.2 v

end TensorOS.E2
