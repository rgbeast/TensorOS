module

public import TensorOS.MeasurableEquivalence
public import TensorOS.CountableAxioms

@[expose] public section

/-!
# Measurable tests for the Euclidean axioms and the sampling bound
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
namespace Reduction
variable {ι : Type*} {P : X → ι → Prop}

lemma allMeasurable [Countable ι] (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact MeasurableSet.iInter h

lemma someMeasurable [Countable ι] (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∃ i, P x i} := by
  rw [show {x | ∃ i, P x i} = ⋃ i, {x | P x i} by ext; simp]
  exact MeasurableSet.iUnion h

lemma onMeasurable {E : Set ι} (hc : E.Countable)
    (h : ∀ i ∈ E, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i ∈ E, P x i} := by
  rw [show {x | ∀ i ∈ E, P x i} = ⋂ i ∈ E, {x | P x i} by ext; simp]
  exact MeasurableSet.biInter hc h

lemma eventuallyMeasurable {G : X → ℕ → Prop}
    (h : ∀ k, MeasurableSet {x | G x k}) :
    MeasurableSet {x | ∀ᶠ k in atTop, G x k} := by
  simp_rw [eventually_atTop]
  exact someMeasurable fun j => onMeasurable (Set.to_countable (Ici j)) (fun k _ => h k)

end Reduction

namespace SchwingerMeasurable
open Reduction Sampling
variable (h : SchwingerMeasurable S)
include h

lemma question (c : Question r) : MeasurableSet {x | pass (S x) c} := by
  cases c with
  | normalize i f => exact measurableSet_eq_fun (h.eval i f) measurable_const
  | translate i _ f g _ => exact measurableSet_eq_fun (h.eval i f) (h.eval i g)
  | symmetric i σ f g _ => exact measurableSet_eq_fun (h.eval (i ∘ σ) g) (h.eval i f)
  | rotate i U _ f g _ =>
    apply measurableSet_eq_fun _ (h.eval i g)
    apply Finset.measurable_fun_sum
    intro j _
    exact measurable_const.mul (h.eval _ _)
  | positive c =>
    apply (Reconstruction.nonnegative_closed.measurableSet).preimage
    apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    exact measurable_const.mul (measurable_const.mul (h.eval _ _))

variable [Countable Tag]

theorem basic : MeasurableSet {x | Basic (S x)} := by
  simp_rw [← checks_iff]
  exact onMeasurable (Reduction.countable r) (fun c _ => h.question c)

theorem sampling : MeasurableSet {x | SampleBound (S x)} := by
  unfold SampleBound
  apply allMeasurable
  intro n
  apply allMeasurable
  intro i
  apply someMeasurable
  intro C
  apply someMeasurable
  intro N
  apply onMeasurable (Sampling.countable n)
  intro t _
  apply eventuallyMeasurable
  intro k
  exact measurableSet_le (h.eval (joined i i) (Sampling.test t k)).norm measurable_const

end SchwingerMeasurable

end TensorOS
