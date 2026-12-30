module

public import TensorOS.ReverseCluster

@[expose] public section

/-!
# Equivalence of the flat-test cluster axiom with mixed point decay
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
open Reverse

theorem margin_sq (d : Space3) :
    Cluster.margin (Last.pos (0,d))^2 = spaceSq (step d) := by
  let x := Last.pos (0,d)
  change (‖Last.spatial x‖ - |(0 : ℝ)|)^2 = _
  rw [abs_zero,sub_zero,EuclideanSpace.real_norm_sq_eq,spaceSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i <;> rfl

theorem E4.along (c : E4 S) (e : E2 S) (et : E1a S) (h : OrderedDensity S A)
    (a b : Word r) {d : ℕ → Space3} (hd : escapes d) :
    Tendsto (fun k => pointForm A a (b.across (d k))) atTop
      (𝓝 (conj (A a.labels a.config) * A b.labels b.config)) := by
  apply c.points_along e et h (d := d) _ a b
  intro R hR
  filter_upwards [hd.eventually (eventually_gt_atTop R)] with k hk
  rw [← margin_sq]
  exact pow_lt_pow_left₀ hk hR.le (by decide)

theorem E4.mixed (c : E4 S) (e : E2 S) (et : E1a S) (h : OrderedDensity S A) :
    MixedDecay A :=
  mixed_of_spatial e et h (fun a b _ hd => c.along e et h a b hd)

theorem mixed_iff (u : Normalized S) (v : E1 S) (e : E2 S) (p : E3 S)
    (h : OrderedDensity S A) : MixedDecay A ↔ E4 S := by
  refine ⟨fun m => ?_,fun c => c.mixed e v.translation h⟩
  let data : SectorData r :=
    ⟨S,u,v,e,p,m.transfer h (e.full_density u v p).ordered⟩
  exact fun {_ _} => data.cluster

def E4.sectors (c : E4 S) (u : Normalized S) (v : E1 S) (e : E2 S) (p : E3 S) :
    SectorData r :=
  ⟨S,u,v,e,p,c.mixed e v.translation (e.full_density u v p).ordered⟩

end TensorOS
