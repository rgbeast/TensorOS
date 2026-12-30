module

public import TensorOS.ConnectedStates

@[expose] public section

/-!
# Time transfer between a smeared packet and a point state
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
namespace E2
variable (e : E2 S) (et : E1a S) (h : OrderedDensity S A)
include et h

theorem state_transfer (a : Packet r) (b : Word r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪e.vector (a.later s hs),e.state (b.later t ht)⟫_ℂ =
      ⟪e.vector a,e.state (b.later (s+t) (add_nonneg hs ht))⟫_ℂ := by
  have hm (u : ℝ) (hu : 0 ≤ u) :
      Tendsto (fun j => e.vector ((b.approximation.packet j).later u hu)) atTop
        (𝓝 (e.state (b.later u hu))) :=
    e.state_limit h (b.approximation.shift (time u) (by rwa [time_time]))
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (hm t ht)) ?_
  refine (tendsto_const_nhds.inner (hm (s+t) (add_nonneg hs ht))).congr' ?_
  filter_upwards with j
  rw [e.gram,e.gram,a.combine_time _ et]

theorem transfer_bound (a : Packet r) (b : Word r) (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖⟪e.vector a,e.state (b.later t (hs.trans ht)) - A b.labels b.config • e.omega⟫_ℂ‖ ≤
      ‖e.fluctuation (a.later s hs)‖ * ‖e.state b‖ := by
  let q := b.later (t-s) (sub_nonneg.mpr ht)
  have hv : ⟪e.vector (a.later s hs),e.state q⟫_ℂ =
      ⟪e.vector a,e.state (b.later t (hs.trans ht))⟫_ℂ := by
    unfold q
    rw [e.state_transfer et h a b hs (sub_nonneg.mpr ht)]
    simp
  have he : ⟪e.omega,e.state q⟫_ℂ = A b.labels b.config :=
    (e.state_mean h q).trans (h.translate et _ b.positive.1 _)
  have hl : ⟪e.vector a,e.state (b.later t (hs.trans ht)) - A b.labels b.config • e.omega⟫_ℂ =
      ⟪e.fluctuation (a.later s hs),e.state q⟫_ℂ := by
    rw [inner_sub_right,inner_smul_right,← inner_conj_symm _ (e.omega),e.packet_mean,
      fluctuation,inner_sub_left,hv,inner_smul_left,he,mean_later et,mul_comm]
  rw [hl]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h.later_norm et e b (sub_nonneg.mpr ht)) (norm_nonneg _))

end E2

end TensorOS
