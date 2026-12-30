module

public import TensorOS.FlatPairing

@[expose] public section

/-!
# Finite quadratures independent of the correlation functions

A simple approximation to the identity supplies the nodes. Each
measurable cell is clipped to a unit ball about its node to prevent
the samples from losing the uniform integrable majorant at infinity.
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
open MeasureTheory Metric Separated
namespace Cubature
variable {n : ℕ} {F : Events n → ℂ}

def mesh (n : ℕ) : ℕ → SimpleFunc (Events n) (Events n) :=
  (stronglyMeasurable_id (α := Events n)).approx

lemma mesh_limit (x : Events n) : Tendsto (fun k => mesh n k x) atTop (𝓝 x) :=
  stronglyMeasurable_id.tendsto_approx x

def cell (k : ℕ) (y : Events n) :=
  (clear n ∩ ((mesh n k) ⁻¹' {y})) ∩ closedBall y 1

lemma cell_measurable (k : ℕ) (y : Events n) : MeasurableSet (cell k y) :=
  ((clear_open n).measurableSet.inter ((mesh n k).measurableSet_fiber y)).inter
    measurableSet_closedBall

def sample (k : ℕ) (G : Events n → ℂ) (x : Events n) :=
  ∑ y ∈ (mesh n k).range, (cell k y).indicator (fun _ => G y) x

lemma sample_eq (k : ℕ) (G : Events n → ℂ) (x : Events n) :
    sample k G x = (cell k (mesh n k x)).indicator (fun _ => G (mesh n k x)) x := by
  classical
  apply Finset.sum_eq_single_of_mem _ ((mesh n k).mem_range_self x)
  intro y _ hy
  exact indicator_of_notMem (fun h => hy (show mesh n k x = y from h.1.2).symm) _

def sum (k : ℕ) (G : Events n → ℂ) : ℂ :=
  ∑ y ∈ (mesh n k).range, volume.real (cell k y) • G y

lemma integrable (k : ℕ) (G : Events n → ℂ) : Integrable (sample k G) := by
  apply integrable_finsetSum
  intro y _
  apply (integrable_indicator_iff (cell_measurable k y)).mpr
  exact (integrableOn_const measure_closedBall_lt_top.ne).mono_set inter_subset_right

lemma integral_eq (k : ℕ) (G : Events n → ℂ) :
    (∫ x, sample k G x) = sum k G := by
  have hi (y : Events n) (_ : y ∈ (mesh n k).range) :
      Integrable ((cell k y).indicator (fun _ => G y)) :=
    (integrable_indicator_iff (cell_measurable k y)).mpr
      ((integrableOn_const measure_closedBall_lt_top.ne).mono_set inter_subset_right)
  simp only [sample,sum,integral_finsetSum _ hi,integral_indicator_const _ (cell_measurable k _)]

end Cubature

end TensorOS
