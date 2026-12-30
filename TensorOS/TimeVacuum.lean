module

public import TensorOS.ShiftTransfer

@[expose] public section

/-!
# The strong time limit from a diagonal test on packets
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
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ}
namespace TimeSmall
variable (c : TimeSmall S s) (u : Normalized S) (et : E1a S) (e : E2 S)
    (hs : 0 < s) (h : OrderedDensity S A)
include c u et hs

theorem small_vector (a : Packet r) (hp : PacketGrid.selected a) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, ∃ ht : 0 ≤ t, ‖e.fluctuation (a.later t ht)‖ < ε := by
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (by positivity : 0 < ε^2)
  obtain ⟨k,hk⟩ := c a hp j
  have ht : 0 ≤ (k:ℝ)*s/2 := by positivity
  refine ⟨_,ht,lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [e.fluctuation_later et u,add_halves]
  exact hk.trans hj

include h

theorem strong (b : Word r) {t : ℕ → ℝ} (h₀ : ∀ k, 0 ≤ t k) (ht : Tendsto t atTop atTop) :
    Tendsto (fun k => e.state (b.later (t k) (h₀ k))) atTop
      (𝓝 (A b.labels b.config • e.omega)) := by
  obtain ⟨v,hv⟩ := h.later_limit et e b h₀ ht
  suffices he : v - A b.labels b.config • e.omega = 0 by rwa [← sub_eq_zero.mp he]
  apply (PacketGrid.total e).test
  rintro ⟨a,hp⟩
  let w := A b.labels b.config • e.omega
  change ⟪e.vector a,v - w⟫_ℂ = 0
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨t₀,ht₀,ha⟩ := c.small_vector u et e hs a hp (ε/(‖e.state b‖+1)) (by positivity)
  have hh := (lt_div_iff₀ (by positivity : 0 < ‖e.state b‖+1)).mp ha
  apply le_of_tendsto (tendsto_const_nhds.inner (hv.sub_const w)).norm
  filter_upwards [ht.eventually (eventually_ge_atTop t₀)] with k hk
  refine (e.transfer_bound et h a b ht₀ hk).trans ?_
  linarith [norm_nonneg (e.fluctuation (a.later t₀ ht₀))]

end TimeSmall

end TensorOS
