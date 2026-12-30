module

public import TensorOS.MixedDecay

@[expose] public section

/-!
# Euclidean hypotheses for moving two clusters into a fixed time sector

The value at a collision is chosen to be zero by the chart construction.
Only off-diagonal values contribute when pairing with a flat test.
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

structure SectorData (r : Tag → ℕ) where
  S : Distributions r
  normalized : Normalized S
  invariance : E1 S
  positive : E2 S
  symmetry : E3 S
  simultaneous : MixedDecay (densityOf S)

namespace SectorData
variable (h : SectorData r)

abbrev point : Schwinger r := densityOf h.S

theorem full : FullDensity h.S h.point :=
  E2.full_density h.positive h.normalized h.invariance h.symmetry

theorem permute (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r) (x : Events n) :
    h.point (i ∘ σ) (rearrange σ x) = h.point i x := by
  by_cases hx : Injective x
  · exact h.full.permuted h.symmetry σ i hx
  have hu : ¬Injective (rearrange σ x) := fun he =>
    hx (fun a b hab => σ.symm.injective (he (by
      change x (σ (σ.symm a)) = x (σ (σ.symm b))
      simpa using hab)))
  simp only [point,densityOf,fromOrdered,dite_eq_right hx,dite_eq_right hu]

theorem translate (a : Point) (i : Fin n → Index r) {x : Events n} (hx : Injective x) :
    h.point i (move 1 a x) = h.point i x :=
  h.full.translate h.invariance.translation a i hx

abbrev pstate (a : Word r) := E2.state (S := h.S) h.positive a

theorem simultaneous_bound (a b : Word r) (d : Space3) {s : ℝ} (hs : 0 ≤ s) :
    ‖pointForm (h.point) a ((b.later s hs).across d)‖ ≤
      ‖h.pstate a‖ * ‖h.pstate b‖ := by
  let e : E2 (h.S) := h.positive
  rw [← e.point_inner h.full.ordered,← e.spatial_state h.invariance.translation h.full.ordered]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (h.full.ordered.later_norm h.invariance.translation e b hs) (norm_nonneg _)

end SectorData

end Reverse

end TensorOS
