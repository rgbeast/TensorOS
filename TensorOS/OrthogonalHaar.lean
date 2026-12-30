module

public import TensorOS.AdjointCovariance

@[expose] public section

/-!
# Invariant averages on the orthogonal group in four dimensions
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Cartesian

open MeasureTheory
variable {n m : ℕ}

abbrev Group4 := Matrix.orthogonalGroup (Fin 4) ℝ

lemma entry_bound (R : Group4) (i j : Fin 4) : |R.val i j| ≤ 1 := by
  have h : (R.val * R.valᵀ) i i = 1 := by rw [(mem_orthogonalGroup_iff _ _).mp R.property]; simp
  have he : ∑ k, R.val i k ^ 2 = 1 := by simpa [Matrix.mul_apply,sq] using h
  have hl := Finset.single_le_sum (f := fun k => R.val i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact hl.trans_eq he) zero_le_one

lemma compact : IsCompact (Group4 : Set Mat) := by
  have h : IsCompact {A : Mat | ∀ i j, A i j ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite (fun _ : Fin 4 => isCompact_pi_infinite
      (fun _ : Fin 4 => isCompact_Icc))
  refine h.of_isClosed_subset ?_ fun R hR i j => abs_le.mp (entry_bound ⟨R,hR⟩ i j)
  have e : (Group4 : Set Mat) = {A : Mat | A * Aᵀ = 1} :=
    Set.ext fun _ => mem_orthogonalGroup_iff _ _
  rw [e]
  exact isClosed_eq (by fun_prop) continuous_const

scoped instance group_compact : CompactSpace Group4 := isCompact_iff_compactSpace.mp compact

scoped instance group_topological : IsTopologicalGroup Group4 where
  continuous_inv := by
    apply continuous_induced_rng.mpr
    exact continuous_subtype_val.star

scoped instance group_measurable : MeasurableSpace Group4 := borel Group4
scoped instance group_borel : BorelSpace Group4 := ⟨rfl⟩

def measure : Measure Group4 := Measure.haar
scoped instance invariant : measure.IsHaarMeasure := by unfold measure; infer_instance

theorem average_left (f : Group4 → ℝ) (R : Group4) :
    (∫ A, f (R * A) ∂measure) = ∫ A, f A ∂measure :=
  integral_mul_left_eq_self f R

lemma integrable {f : Group4 → ℝ} (h : Continuous f) : Integrable f measure :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma coe_inv (R : Group4) : (R⁻¹).val = R.valᵀ := by
  rfl

end TensorOS.Cartesian
