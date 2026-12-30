module

public import TensorOS.PacketEstimate

@[expose] public section

/-!
# The uniform L¹ estimate for arbitrary packet shapes

Uniform means that the same constants work on each finite set of
species throughout the hierarchy, after including the displayed
arity, position, and separation factors.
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

open MeasureTheory Metric Gaps RealDiagonal
open Sampling (square LocalTest)
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r}

/-- A uniform estimate for arbitrary localized packets of each component
word. There is no normalization or derivative requirement on the packet. -/
def LocalPacketGrowth (S : Distributions r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (C : ℝ) (b : ℕ), 0 < C ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
    ∀ (t : Target n) (a : LocalTest n), tsupport ⇑a.f ⊆ closedBall (x t) (spacing t/2) →
      ‖S (joined i i) (square a)‖ ≤ (C * budget t ^ b)^(n+n) * (∫ y, ‖a.f y‖)^2

theorem ReflectedGrowth.packets (g : ReflectedGrowth S)
    (u : Normalized S) (e : E1 S) (p : E2 S) : LocalPacketGrowth S := by
  intro T ht
  obtain ⟨C,b,hc,h⟩ := g T ht
  refine ⟨C*2^b,b,by positivity,?_⟩
  intro n hn i hi t a ha
  have hp := budget_pos t hn
  have hd : 0 < spacing t := t.property.1
  have hu : spacing t ≤ 1 := t.property.2.1
  rw [pow_add,← sq]
  apply p.packet_bound (p.ordered u e) i a (by positivity)
  intro y hy
  have hr := half_pos hd
  have hs : 0 < Sites.size ‖y‖ (spacing t/2) :=
    zero_lt_one.trans_le (Sites.size_one (norm_nonneg _) hr)
  apply (h hn hr ((half_lt_self hd).le.trans hu) i hi y (safe_near t (ha hy))).trans
  rw [pow_add,← sq, mul_assoc C,← mul_pow]
  have hb := size_near t (ha hy)
  gcongr

end TensorOS
