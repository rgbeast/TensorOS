module

public import TensorOS.DiagonalEquivalence
public import TensorOS.Smearing

@[expose] public section

/-!
# Local reflected estimates without derivatives of the packet

The norm of a reflected point state controls every compactly supported
joint test in a fixed neighborhood, with its L¹ norm as the only cost.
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

open MeasureTheory Metric Gaps Sampling
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
variable {n : ℕ} {y : Events n} {B : ℝ}

namespace E2

lemma point_norm (p : E2 S) (h : OrderedDensity S A) (i : Fin n → Index r)
    (hy : y ∈ positiveTimes n) :
    ‖p.point i y‖^2 = ‖A (joined i i) (glue y y)‖ := by
  have he := congrArg norm (p.points h i i hy hy)
  rwa [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),norm_mul,parity_norm,one_mul] at he

lemma square_norm (p : E2 S) (i : Fin n → Index r) (a : LocalTest n) :
    ‖p.vector (a.packet i)‖^2 = ‖S (joined i i) (square a)‖ := by
  have he := congrArg norm (p.gram (a.packet i) (a.packet i))
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),reflectedForm,norm_mul,parity_norm,one_mul] at he
  exact he

/-- From uniform point-state bounds to packet bounds with no derivative
of the packet. The test can be complex and need not have integral one. -/
theorem packet_bound (p : E2 S) (h : OrderedDensity S A)
    (i : Fin n → Index r) (a : LocalTest n) (hb : 0 ≤ B)
    (hp : ∀ x ∈ tsupport ⇑a.f, ‖A (joined i i) (glue x x)‖ ≤ B^2) :
    ‖S (joined i i) (square a)‖ ≤ B^2 * (∫ x, ‖a.f x‖)^2 := by
  rw [← p.square_norm,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [p.integral_representation h a.compact,smeared]
  have hw (x : Events n) : ‖p.weightedPoint (a.packet i) x‖ ≤ B * ‖a.f x‖ := by
    change ‖a.f x • p.point i x‖ ≤ _
    rw [norm_smul,mul_comm]
    by_cases hx : a.f x = 0
    · simp [hx]
    have hs := subset_tsupport a.f hx
    have hk := hp _ hs
    rw [← p.point_norm h _ (a.inside hs)] at hk
    exact mul_le_mul_of_nonneg_right (le_of_sq_le_sq hk hb) (norm_nonneg _)
  have hi := a.f.continuous.integrable_of_hasCompactSupport (μ := volume) a.compact
  apply (norm_integral_le_of_norm_le (hi.norm.const_mul B) (ae_of_all _ hw)).trans_eq
  rw [integral_const_mul]

end E2

namespace RealDiagonal

lemma safe_near (t : Target n) (hy : y ∈ closedBall (x t) (spacing t/2)) :
    Safe (spacing t/2) (fun j => y j 0) := by
  have he : ‖y-x t‖ ≤ spacing t/2 := by simpa [mem_closedBall,dist_eq_norm] using hy
  have ht : Safe (spacing t) (fun j => x t j 0) := t.property.2.2
  have hall (j : Fin n) : |y j 0 - x t j 0| ≤ spacing t/2 :=
    (norm_le_pi_norm ((y-x t) j) 0).trans ((norm_le_pi_norm (y-x t) j).trans he)
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · linarith [ht.1 i,(abs_le.mp (hall i)).1]
  · linarith [ht.2 _ _ hij,(abs_le.mp (hall i)).2,(abs_le.mp (hall j)).1]

lemma size_near (t : Target n) (hy : y ∈ closedBall (x t) (spacing t/2)) :
    (n:ℝ) * Sites.size ‖y‖ (spacing t/2) ≤ 2 * budget t := by
  have he : ‖y-x t‖ ≤ spacing t/2 := by simpa [mem_closedBall,dist_eq_norm] using hy
  have hk := (norm_sub_norm_le y (x t)).trans he
  have hu : spacing t ≤ 1 := t.property.2.1
  rw [budget,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Sites.size,Sites.size,inv_div,div_eq_mul_inv]
  linarith [norm_nonneg (x t)]

end RealDiagonal

end TensorOS
