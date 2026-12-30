module

public import TensorOS.MeasurableChecks

@[expose] public section

/-!
# Measurable domains of reconstruction and gapped reconstruction

Countability of species is needed for the countable intersections.
The spacings are arbitrary positive real numbers.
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
open MeasureTheory Separated
open JointVacuum (JointTest)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {X : Type*} [MeasurableSpace X]
    {B : X → Kernels r} {S : X → Distributions r}
namespace SchwingerMeasurable
open Reduction
variable (h : SchwingerMeasurable S)
include h

lemma connected_re (a : Packet r) (s : ℝ) :
    Measurable (fun x => (connected (S x) s a a).re) := by
  have hm : Measurable (fun x => mean (S x) a) := h.eval a.labels a.zeroTest
  have hg : Measurable (fun x => gap (S x) a a s) := by
    unfold gap translatedForm
    split
    · exact measurable_const.mul (h.eval _ _)
    · exact measurable_const
  exact Complex.continuous_re.measurable.comp
    (hg.sub ((Complex.continuous_conj.measurable.comp hm).mul hm))

variable [Countable Tag]

theorem small (s : ℝ) : MeasurableSet {x | TimeSmall (S x) s} := by
  unfold TimeSmall
  apply onMeasurable (PacketGrid.selected_countable (r := r))
  intro a _
  exact allMeasurable fun j => someMeasurable fun k =>
    measurableSet_lt (h.connected_re a _) measurable_const

theorem gap {μ : X → ℝ} (hm : Measurable μ) (s : ℝ) :
    MeasurableSet {x | GridGap (S x) s (μ x)} := by
  unfold GridGap
  apply onMeasurable (PacketGrid.selected_countable (r := r))
  intro a _
  exact measurableSet_le (h.connected_re a s)
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hm).neg).mul (h.connected_re a 0))

theorem range : MeasurableSet {x | ∃! D : Kernels r, FullBoundary (S x) D ∧ WightmanAxioms D} := by
  simp_rw [← cluster_correspondence zero_lt_one]
  exact h.basic.inter (h.sampling.inter (h.small 1))

theorem gapped {μ : X → ℝ} (hm : Measurable μ) (hp : ∀ x, 0 < μ x) :
    MeasurableSet {x | ∃! D : Kernels r, FullBoundary (S x) D ∧ ∃ w : WightmanAxioms D,
      EnergyGap w (μ x)} := by
  have he (x : X) := gap_correspondence (S := S x) zero_lt_one (hp x)
  simp_rw [← he]
  exact h.basic.inter (h.sampling.inter (h.gap hm 1))

end SchwingerMeasurable

theorem WightmanMeasurable.gap [Countable Tag] (h : WightmanMeasurable B)
    (w : ∀ x, WightmanAxioms (B x)) {μ : X → ℝ} (hm : Measurable μ) :
    MeasurableSet {x | EnergyGap (w x) (μ x)} := by
  have hs := h.inversion (fun x => Reverse.full (w x)) w
  have he (x : X) := (Reverse.full (w x)).gap (w x) zero_lt_one (μ x)
  simp_rw [he]
  exact hs.gap hm 1

end TensorOS
