module

public import TensorOS.SpatialStates

@[expose] public section

/-!
# Compact packet states as Bochner integrals of unsmeared states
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

theorem smeared_inner (ha : HasCompactSupport ⇑a.test) (hb : HasCompactSupport ⇑b.test) :
    ⟪e.smeared a,e.smeared b⟫_ℂ = reflectedForm S a b :=
  (e.realization h).smeared_inner h (a := a) (b := b) ha hb

theorem smeared_weak (u : e.Space) {b : Word r} (p : b.Approximation) :
    Tendsto (fun k => ⟪u,e.smeared (p.packet k)⟫_ℂ) atTop (𝓝 ⟪u,e.state b⟫_ℂ) := by
  have hc : ContinuousOn (fun x => ⟪u,e.point b.labels x⟫_ℂ) (positiveTimes b.size) :=
    fun _ hx => (continuousAt_const.inner (e.point_cont h _ hx)).continuousWithinAt
  have ht := p.tends.integral (positiveTimes_open _) b.positive hc
  rw [e.point_eq _ b.positive] at ht
  refine ht.congr' ?_
  filter_upwards with k
  rw [smeared,← integral_inner (e.weightedPoint_integrable h (a := p.packet k)
    (p.tends.probe k).compact)]
  apply integral_congr_ae
  filter_upwards with x
  change ⟪u,e.point b.labels x⟫_ℂ * (p.tests k) x =
    ⟪u,(p.tests k) x • e.point b.labels x⟫_ℂ
  rw [inner_smul_right,mul_comm]

theorem smeared_state (ha : HasCompactSupport ⇑a.test) (b : Word r) :
    ⟪e.smeared a,e.state b⟫_ℂ = ⟪e.vector a,e.state b⟫_ℂ := by
  refine tendsto_nhds_unique (e.smeared_weak h _ b.approximation) ?_
  refine (tendsto_const_nhds.inner (e.state_limit h b.approximation)).congr' ?_
  filter_upwards with k
  rw [e.gram,e.smeared_inner h ha (b.approximation.tends.probe k).compact]

end E2

end TensorOS
