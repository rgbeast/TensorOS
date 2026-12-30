module

public import TensorOS.PacketIntegral

@[expose] public section

/-!
# Identification with the original packet, including the null space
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
namespace E2
open MeasureTheory
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ} {S : Distributions r} {A : Schwinger r}
    {x : Events n} {y : Events m} (e : E2 S)
variable {a b : Packet r} (h : OrderedDensity S A)
include h

lemma smeared_perp (ha : HasCompactSupport ⇑a.test) {u : e.Space}
    (hu : ∀ b, ⟪u,e.state b⟫_ℂ = 0) : ⟪u,e.smeared a⟫_ℂ = 0 := by
  rw [smeared,← integral_inner (e.weightedPoint_integrable h (a := a) ha)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards with x
  unfold weightedPoint
  by_cases hx : a.test x = 0
  · simp [hx]
  rw [inner_smul_right,e.point_eq _ (a.support (subset_tsupport _ hx)),hu,mul_zero]
  rfl

theorem integral_representation (ha : HasCompactSupport ⇑a.test) :
    e.vector a = e.smeared a := by
  have he := e.smeared_perp h (a := a) ha (u := e.vector a-e.smeared a)
    (fun b => by rw [inner_sub_left,e.smeared_state h ha,sub_self])
  have hv := e.smeared_inner h (a := a) (b := a) ha ha
  rw [← e.gram] at hv
  rw [inner_sub_left,sub_eq_zero] at he
  have ht := congrArg conj he
  rw [inner_conj_symm,inner_conj_symm] at ht
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he,ht,hv,sub_self]

theorem compact_perp (ha : HasCompactSupport ⇑a.test) {u : e.Space}
    (hu : ∀ b, ⟪u,e.state b⟫_ℂ = 0) : ⟪u,e.vector a⟫_ℂ = 0 := by
  rw [e.integral_representation h ha]
  exact e.smeared_perp h ha hu

end E2

end TensorOS
