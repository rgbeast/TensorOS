module

public import TensorOS.StrongTime
public import TensorOS.Reality

@[expose] public section

/-!
# Simultaneous time and space factorization on the ordered chamber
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
open MeasureTheory Separated ComponentData
open scoped InnerProductSpace
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A D : Schwinger r}

def escapes (d : ℕ → Space3) :=
  Tendsto (fun k => Cluster.margin (Last.pos (0,d k))) atTop atTop

def MixedDecay (A : Schwinger r) : Prop :=
  ∀ (a b : Word r) {d : ℕ → Space3}, escapes d →
    ∀ {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k), Tendsto s atTop atTop →
    Tendsto (fun k => pointForm A a ((b.later (s k) (hs k)).across (d k))) atTop
      (𝓝 (conj (A a.labels a.config) * A b.labels b.config))

theorem MixedDecay.transfer (m : MixedDecay A) (h : OrderedDensity S A)
    (k : OrderedDensity S D) : MixedDecay D := by
  intro a b d hd s hs ht
  have he := m a b hd hs ht
  dsimp only at he ⊢
  rw [h.unique k a.labels a.positive.1,h.unique k b.labels b.positive.1] at he
  apply he.congr'
  filter_upwards with j
  let c := (b.later (s j) (hs j)).across (d j)
  exact congrArg (parity a.labels * ·) (h.unique k (joined a.labels c.labels) (glue_ordered a.positive c.positive))

lemma diagonal_limit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : ℕ → H ≃ₗᵢ[ℂ] H} {u v : H} {y : ℕ → H} {b : ℂ}
    (hy : Tendsto y atTop (𝓝 v))
    (he : ∀ l, Tendsto (fun k => ⟪u,T k (y l)⟫_ℂ) atTop (𝓝 b)) :
    Tendsto (fun k => ⟪u,T k (y k)⟫_ℂ) atTop (𝓝 b) := by
  have hu : Tendsto (fun k => ⟪u,T k v⟫_ℂ) atTop (𝓝 b) :=
    unitary_limit (x := fun _ => u) (a := fun _ => b)
      tendsto_const_nhds hy tendsto_const_nhds he
  have hz : Tendsto (fun k => ‖u‖ * ‖y k - v‖ + dist ⟪u,T k v⟫_ℂ b) atTop (𝓝 0) := by
    simpa using! (((hy.sub (tendsto_const_nhds (x := v))).norm.const_mul ‖u‖).add
      (hu.dist (tendsto_const_nhds (x := b))))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun k => dist_nonneg) (fun k => ?_)
  have hk := unitary_error (T k) u (y k) u v
  simp only [sub_self,norm_zero,zero_mul,zero_add] at hk
  exact (dist_triangle _ _ _).trans (add_le_add hk le_rfl)

theorem mixed_of_spatial (e : E2 S) (et : E1a S) (p : OrderedDensity S A)
    (decay : ∀ (a b : Word r) {d : ℕ → Space3}, escapes d →
      Tendsto (fun k => pointForm A a (b.across (d k))) atTop
        (𝓝 (conj (A a.labels a.config) * A b.labels b.config))) : MixedDecay A := by
  intro a b d hd s hs ht
  let b' := fun k => b.later (s k) (hs k)
  let T := fun k => e.spatial et (d k)
  obtain ⟨v,hv⟩ := p.later_limit et e b hs ht
  have hu (l : ℕ) : Tendsto (fun k => ⟪e.state a,T k (e.state (b' l))⟫_ℂ) atTop
      (𝓝 (conj (A a.labels a.config) * A b.labels b.config)) := by
    have ha : A (b' l).labels (b' l).config = A b.labels b.config :=
      p.translate et _ b.positive.1 (time (s l))
    have hl := decay a (b' l) hd
    rw [ha] at hl
    refine hl.congr' ?_
    filter_upwards with k
    simp only [T,e.spatial_state et p,e.point_inner p]
  apply (diagonal_limit (T := T) (u := e.state a) hv hu).congr'
  filter_upwards with k
  simp only [T,e.spatial_state et p,e.point_inner p]

end Reverse

end TensorOS
