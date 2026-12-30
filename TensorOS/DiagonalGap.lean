module

public import TensorOS.ConnectedStates

@[expose] public section

/-!
# Iterating a single diagonal inequality to force clustering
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

/-- Each test consists of just one packet of one word length and one
component list. No cross terms between different words are requested. -/
def DiagonalBound (S : Distributions r) (s μ : ℝ) : Prop :=
  ∀ a : Packet r, (connected S s a a).re ≤ Real.exp (-(s*μ)) * (connected S 0 a a).re

theorem PacketBound.diagonal (h : PacketBound S s μ) : DiagonalBound S s μ := by
  intro a
  obtain ⟨b,hb,he⟩ := h ({()} : Finset Unit) (fun _ => a) (fun _ => 1)
  simp only [Finset.sum_singleton,map_one,one_mul] at he
  have hh := congrArg Complex.re he
  simp only [stepMatrix,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hh
  exact sub_nonneg.mp (hb.trans_eq hh.symm)

lemma connected_shift (et : E1a S) (a b : Packet r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    connected S s (a.later t ht) (b.later t ht) = connected S (s+(t+t)) a b := by
  rw [connected,gap_eq _ _ _ hs,mean_later et,mean_later et,Packet.later_add,
    a.combine_time b et,show s+(t+t) = t+(s+t) by ring,connected,
    gap_eq _ _ _ (add_nonneg ht (add_nonneg hs ht))]

namespace DiagonalBound
variable (h : DiagonalBound S s μ) (et : E1a S) (hs : 0 < s)
include h et hs

theorem iterate (a : Packet r) (k : ℕ) :
    (connected S (k*s) a a).re ≤ Real.exp (-(s*μ))^k * (connected S 0 a a).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : 0 ≤ (k:ℝ)*s/2 := by positivity
    have hh := h (a.later _ ht)
    rw [connected_shift et _ _ hs.le,connected_shift et _ _ le_rfl,add_halves,zero_add] at hh
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,pow_succ',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

theorem small (hm : 0 < μ) : TimeSmall S s := by
  intro a _ j
  have hε : 0 < 1 / ((j:ℝ)+1) := by positivity
  have hl : Real.exp (-(s*μ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hl).mul_const
    (connected S 0 a a).re
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨k,(h.iterate et hs a k).trans_lt hk⟩

end DiagonalBound

end TensorOS
