module

public import TensorOS.BlockSeparation

@[expose] public section

/-!
# Clustering in sectors with divergent time and spatial projections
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
variable (h : SectorData r)
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}

theorem point_reality (i : Fin n → Index r) (hx : Injective x) :
    conj (h.point i x) = parity i * h.point i (theta x) := by
  exact h.full.reality_trace h.invariance.translation h.positive h.symmetry i hx

theorem raised_left (i : Fin n → Index r) (hx : apartTimes x) :
    conj (h.point (raised i (apart_reflect hx)).labels (raised i (apart_reflect hx)).config) =
      parity i * h.point i x := by
  rw [raised_value,point_reality h _ (theta_clear n (apart_injective hx)),
    show theta (theta x) = x from funext fun k => reflect_twice (x k)]

theorem point_cluster (i : Fin n → Index r) (j : Fin m → Index r)
    (hx : apartTimes x) (hy : apartTimes y) {t : ℕ → Point}
    (hs : Tendsto (fun k => t k 0) atTop atTop) (hd : escapes (spacePart ∘ t)) :
    Tendsto (fun k => h.point (Fin.append i j) (slide x y (t k))) atTop
      (𝓝 (h.point i x * h.point j y)) := by
  have hu : Tendsto (fun k => delay x y (t k)) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [hs.eventually (eventually_ge_atTop (r + (height x + height y)))] with k hk
    exact le_max_of_le_left (le_sub_iff_add_le.mpr hk)
  have hm : MixedDecay h.point := h.simultaneous
  have ht := (hm (raised i (apart_reflect hx)) (raised j hy) hd
    (fun k => delay_pos x y (t k)) hu).const_mul (parity i)
  dsimp only at ht
  rw [raised_left h i hx,raised_value h j hy,← mul_assoc,← mul_assoc,parity_sq,one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop (height x + height y))] with k hk
  simp only [Function.comp_apply,slide_form h i j hx hy _ hk,← mul_assoc,parity_sq,one_mul]

theorem point_estimate (i : Fin n → Index r) (j : Fin m → Index r)
    (hx : apartTimes x) (hy : apartTimes y) (t : Point) (ht : height x + height y ≤ t 0) :
    ‖h.point (Fin.append i j) (slide x y t)‖ ≤
      ‖h.pstate (raised i (apart_reflect hx))‖ * ‖h.pstate (raised j hy)‖ := by
  have he := h.simultaneous_bound (raised i (apart_reflect hx)) (raised j hy)
    (spacePart t) (delay_pos x y t)
  rw [slide_form h i j hx hy t ht,norm_mul,parity_norm,one_mul] at he
  exact he

end Reverse

end TensorOS
