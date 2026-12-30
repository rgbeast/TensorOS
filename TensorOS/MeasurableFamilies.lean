module

public import TensorOS.EuclideanInversion
public import TensorOS.LaplaceEquivalence

@[expose] public section

/-!
# Parameter measurability in both directions of the tensor correspondence

There is no common estimate on the input family. The proof uses the
same approximation for each parameter value and takes pointwise limits.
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

structure SchwingerMeasurable (S : X → Distributions r) : Prop where
  eval : ∀ {n : ℕ} (i : Fin n → Index r) (f : ZeroTest n), Measurable (fun x => S x i f)

structure WightmanMeasurable (B : X → Kernels r) : Prop where
  eval : ∀ {n : ℕ} (i : Fin n → Index r) (F : JointTest n), Measurable (fun x => B x i F)

theorem SchwingerMeasurable.inversion (h : SchwingerMeasurable S)
    (b : ∀ x, FullBoundary (S x) (B x)) (w : ∀ x, WightmanAxioms (B x)) :
    WightmanMeasurable B := by
  refine ⟨fun i F => measurable_of_tendsto_metrizable
    (f := fun k x => (factors i)⁻¹ * S x i (Laplace.inverseTest F k))
    (fun k => measurable_const.mul (h.eval _ _)) ?_⟩
  exact tendsto_pi_nhds.mpr fun x => (b x).inversion (w x) i F

namespace WightmanMeasurable
variable (h : WightmanMeasurable B)
include h

lemma trace (i : Fin n → Index r) (z : Events n) :
    Measurable (fun x => euclideanTrace (AnalyticData.canonical (B x)) i z) := by
  simp only [euclideanTrace,AnalyticData.canonical,Forward.kernel,JointVacuum.relative_apply]
  exact measurable_const.mul (h.eval _ _)

lemma gathered (i : Fin n → Index r) (z : Events n) :
    Measurable (fun x => gather (AnalyticData.canonical (B x)) i z) := by
  by_cases hz : Injective z
  · simp only [gather,fromOrdered,dite_eq_left hz,Chart.value]
    apply Finset.measurable_fun_sum
    exact fun _ _ => measurable_const.mul (h.trace _ _)
  simp only [gather,fromOrdered,dite_eq_right hz]
  exact measurable_const

lemma approx (i : Fin n → Index r) (f : ZeroTest n) (k : ℕ) :
    Measurable (fun x => euclideanApprox i f k (B x)) := by
  simp only [euclideanApprox,Cubature.sum,Complex.real_smul]
  apply Finset.measurable_fun_sum
  exact fun _ _ => measurable_const.mul ((h.gathered _ _).mul measurable_const)

theorem inversion (b : ∀ x, FullBoundary (S x) (B x)) (w : ∀ x, WightmanAxioms (B x)) :
    SchwingerMeasurable S := by
  refine ⟨fun i f => measurable_of_tendsto_metrizable (h.approx i f) ?_⟩
  exact tendsto_pi_nhds.mpr fun x => (b x).euclidean_limit (w x) i f

end WightmanMeasurable

theorem family_iff (b : ∀ x, FullBoundary (S x) (B x)) (w : ∀ x, WightmanAxioms (B x)) :
    SchwingerMeasurable S ↔ WightmanMeasurable B :=
  ⟨fun h => h.inversion b w,fun h => h.inversion b w⟩

end TensorOS
