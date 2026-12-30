module

public import TensorOS.TimeCluster

@[expose] public section

/-!
# Centering the Euclidean reflection space at its packet vacuum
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

lemma Packet.later_add (a : Packet r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (a.later s hs).later t ht = a.later (t+s) (add_nonneg ht hs) := by
  have he : shiftTest (time t) (shiftTest (time s) a.test) =
      shiftTest (time (t+s)) a.test := by
    apply SchwartzMap.ext
    intro x
    change a.test (x - (fun _ => time t) - fun _ => time s) =
      a.test (x - fun _ => time (t+s))
    rw [time_add,sub_sub]
    rfl
  unfold later shift
  congr 1

lemma mean_later (et : E1a S) (a : Packet r) (hs : 0 ≤ s) :
    mean S (a.later s hs) = mean S a := by
  refine et a.labels (time s) (a.later s hs).zeroTest a.zeroTest ?_
  intro x
  change a.test x = a.test ((fun k => x k + time s) - fun _ => time s)
  congr 1
  funext k
  exact (add_sub_cancel_right _ _).symm

namespace E2
variable (e : E2 S) (et : E1a S)

def omega : e.Space := e.vector (emptyPacket r)

lemma packet_mean (a : Packet r) : ⟪e.omega,e.vector a⟫_ℂ = mean S a :=
  (e.gram _ a).trans (empty_left S a)

lemma state_mean (h : OrderedDensity S A) (b : Word r) :
    ⟪e.omega,e.state b⟫_ℂ = A b.labels b.config := by
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (e.state_limit h b.approximation)) ?_
  exact (h.mean_limit b.approximation).congr fun _ => (e.packet_mean _).symm

lemma spatial_omega (d : Space3) : e.spatial et d e.omega = e.omega := by
  rw [omega,e.spatial_vector]
  rfl

def fluctuation (a : Packet r) := e.vector a - mean S a • e.omega

lemma fluctuation_gram (u : Normalized S) (a b : Packet r) :
    ⟪e.fluctuation a,e.fluctuation b⟫_ℂ = connected S 0 a b := by
  have he : ⟪e.omega,e.omega⟫_ℂ = 1 :=
    (e.packet_mean (emptyPacket r)).trans (u _ _)
  have hc : ⟪e.vector a,e.omega⟫_ℂ = conj (mean S a) := by
    rw [← e.packet_mean a,inner_conj_symm]
  rw [fluctuation,fluctuation,inner_sub_left,inner_sub_right,
    inner_sub_right,inner_smul_right,inner_smul_left,inner_smul_left,inner_smul_right,
    e.packet_mean,he,hc,e.gram,connected,gap_zero]
  rw [mul_one,sub_self,sub_zero,mul_comm (mean S b)]

lemma fluctuation_norm (u : Normalized S) (a : Packet r) :
    ‖e.fluctuation a‖ ^ 2 = (connected S 0 a a).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),e.fluctuation_gram u]
  rfl

include et

lemma fluctuation_shift (u : Normalized S) (a b : Packet r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪e.fluctuation (a.later s hs),e.fluctuation (b.later t ht)⟫_ℂ =
      connected S (s+t) a b := by
  rw [e.fluctuation_gram u,connected,gap_zero,a.combine_time b et,mean_later et,mean_later et,
    connected,gap_eq _ _ _ (add_nonneg hs ht)]

lemma fluctuation_later (u : Normalized S) (a : Packet r) (hs : 0 ≤ s) :
    ‖e.fluctuation (a.later s hs)‖ ^ 2 = (connected S (s+s) a a).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),e.fluctuation_shift et u]
  rfl

end E2

end TensorOS
