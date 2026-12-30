module

public import TensorOS.ReversePositivity
public import TensorOS.MixedDecay

@[expose] public section

/-!
# Spatial clustering is uniform along a converging family of incoming states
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
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : WightmanAxioms B)
open scoped InnerProductSpace

include h in
lemma across_mixed (a b : Word r) (d : Space3) :
    mixed B (laplacePacket a) (laplacePacket (b.across d)) =
      mixed B (laplacePacket a) ((laplacePacket b).move (Last.pos (0,d))) := by
  let C := Lists.Cut.atLength a.size b.size
  let j := C.join a.labels b.labels
  have hx := positiveTimes_iff.mp a.positive
  have hy := positiveTimes_iff.mp b.positive
  have he := h.kinematics.shifted_pair a.labels b.labels hx hy d
  have hv := (h.kinematics.invariant j).fuse (h.tails j) C hx
    (positiveTimes_iff.mp (b.across d).positive)
  rw [← Word.across_config] at he
  exact hv.trans he.symm

theorem spatial_limit (a b : Word r) {d : ℕ → Space3} (hd : escapes d) :
    Tendsto (fun k => pointForm (point h) a (b.across (d k))) atTop
      (𝓝 (conj (point h a.labels a.config) * point h b.labels b.config)) := by
  let z := fun k => Last.pos (0,d k)
  have ht := (h.mixed_limit (z := z) hd (laplacePacket a) (laplacePacket b)).const_mul
    (conj (factors a.labels) * factors b.labels)
  have he : conj (point h a.labels a.config) * point h b.labels b.config =
      conj (factors a.labels) * factors b.labels *
        (conj (B (laplacePacket a).labels (laplacePacket a).test) *
          B (laplacePacket b).labels (laplacePacket b).test) := by
    rw [laplace_mean h a,laplace_mean h b,map_mul]
    exact mul_mul_mul_comm _ _ _ _
  rw [he]
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [gram_entry h,across_mixed h]
  rfl

end Reverse

end TensorOS
