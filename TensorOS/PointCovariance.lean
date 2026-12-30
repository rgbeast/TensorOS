module

public import TensorOS.PlaneGeneration
public import TensorOS.PolarizedRotations

@[expose] public section

/-!
# From Wightman fields to all Euclidean tensor components

All SO(4) rotations follow from the three coordinate time-space rotations
with simultaneous action on the labels. The quantitative chart bound is
shared with the Euclidean-to-Wightman implication.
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

theorem invariant {U : Mat} (hu : Rotation U) : Invariant h U := by
  have hU := Planes.generated_iff.mpr hu
  clear hu
  induction hU with
  | one => exact one_invariant h
  | step j s g ih => exact Invariant.mul (tilt_invariant h (Planes.axis j) s) ih g.rotation

theorem rotation {U : Mat} (hu : Rotation U) (i : Fin n → Index r) (hx : Injective x) :
    (∑ b : Indices i, tensorEntry (liftMat U) i b * point h (reindex i b) (move U 0 x)) =
      point h i x :=
  (expand h U i (move_clear hu 0 hx)).symm.trans (invariant h hu (basis ∘ i) x hx)

theorem chart (hr : AnalyticData.Represents F B) (i : Fin n → Index r) (p : Chart n) :
    EqOn (point h i) (p.value (euclideanTrace F) i) p.patch := by
  intro y hy
  rw [← rotation h p.proper i (p.clear hy),Chart.value]
  refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_
  exact (permute h p.perm (reindex i b) (move p.matrix 0 y)).symm.trans
    (ordered h hr _ hy)

theorem moderate (i : Fin n → Index r) : Moderate (point h i) :=
  have hr : AnalyticData.Represents (AnalyticData.canonical B) B :=
    AnalyticData.canonical_represents h.spectrum
  moderate_of_charts hr i (point_cont h i) (chart h hr i)

/-- A continuous functional on every flat test space, defined by an
absolutely convergent integral of the point Schwinger function. -/
def construct (h : WightmanAxioms B) : Distributions r :=
  fun i => (moderate h i).pair

theorem construct_apply (i : Fin n → Index r) (a : ZeroTest n) :
    construct h i a = ∫ x, point h i x * a.val x := (moderate h i).pair_apply _

theorem boundary (h : WightmanAxioms B) : Boundary (construct h) B := by
  have hr : AnalyticData.Represents (AnalyticData.canonical B) B :=
    AnalyticData.canonical_represents h.spectrum
  refine ⟨AnalyticData.canonical B,?_,hr⟩
  intro n i f _ hs
  rw [construct_apply]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : f.val y = 0
  · simp [hy]
  rw [ordered h hr i (hs (subset_tsupport _ hy))]

theorem construct_unique (a : FullBoundary S B) (e : E3 S) : @S = @construct Tag r B h := by
  funext n i
  apply ContinuousLinearMap.ext
  intro f
  exact (integral h a e i f).2.trans (construct_apply h i f).symm

end Reverse

end TensorOS
