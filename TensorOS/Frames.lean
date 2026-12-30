module

public import TensorWightman.AnalyticAxioms
public import TensorWightman.WickIdentity
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

/-!
# A boost followed on the right by a spatial rotation

The time coordinate is first in matrix entries and last in the real
Hilbert space of the reconstruction. We relate these two conventions
before factoring a proper orthochronous transformation.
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
open Pairing (dot)

/-- A time-preserving spatial frame, written in time-first coordinates. -/
def Spatial (k : Last.Proper) : Prop := k.val.val timeUnit = timeUnit

lemma vector_entry (a : Last.Proper) (i j : Fin 4) :
    TensorLabels.vector a (unitVec j) i = (matrix a i j : ℂ) := by
  rw [TensorLabels.apply_unit, TensorLabels.column, Last.out_apply]
  have e : front (Last.pos (TensorLabels.unit j)) = Pi.single j 1 := by
    funext l
    change coords (TensorLabels.unit j) l = _
    simp [TensorLabels.unit, Pi.single_apply, eq_comm]
  have h := matrix_action a (Last.pos (TensorLabels.unit j))
  rw [e, mulVec_single_one] at h
  exact congrArg (fun v : Point => (v i : ℂ)) h.symm

lemma spatial_column {k : Last.Proper} (h : Spatial k) (i : Fin 4) :
    matrix k i 0 = if i = 0 then 1 else 0 := by
  have e : front timeUnit = Pi.single 0 1 := by
    ext j
    fin_cases j <;> norm_num [front_apply, timeUnit, Pi.single_apply]
  have he := matrix_action k timeUnit
  rw [show k.val.val timeUnit = timeUnit from h, e, mulVec_single_one] at he
  simpa [Pi.single_apply, eq_comm] using! congrFun he i

lemma spatial_row {k : Last.Proper} (h : Spatial k) (j : Fin 4) :
    matrix k 0 j = if j = 0 then 1 else 0 := by
  have e := congrArg (fun A : Mat => A 0 j) (matrix_proper k).1
  change ((matrix k)ᵀ * metric * matrix k) 0 j = metric 0 j at e
  rw [Matrix.mul_assoc, Matrix.mul_apply] at e
  simp only [transpose_apply, spatial_column h, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  by_cases hj : j = 0
  · subst j
    simp [spatial_column h]
  · simpa [metric, diagonal_apply, hj, Ne.symm hj] using! e

/-- Our boost has time column $(\cosh t,-\sinh t\,d)$. -/
def axisBoost (d : Axis) (t : ℝ) : Last.Proper := (Frame.boostAt (-d.param t)).lin

lemma axis_column (d : Axis) (t : ℝ) :
    (axisBoost d t).val.val timeUnit = Last.pos (γ (d.param t), d.param t) := by
  have h : Last.out (axisBoost d t).val.val = B (-d.param t) := Frame.linear_boost _
  apply Last.pos.symm.injective
  rw [Last.pos.symm_apply_apply]
  have he := congrArg (fun T : Four →L[ℝ] Four => T (1,0)) h
  change Last.pos.symm ((axisBoost d t).val.val timeUnit) = boost (-d.param t) (1,0) at he
  rw [he]
  change (γ (-d.param t) * 1 - dot (-d.param t) 0,
    (0 : Space3) + (dot (-d.param t) 0 / (1 + γ (-d.param t)) - 1) • -d.param t) = _
  simp [γ_neg, dot]

theorem param_surjective (b : Space3) : ∃ (d : Axis) (t : ℝ), d.param t = b := by
  by_cases hb : b = 0
  · exact ⟨alongX, 0, by simp [Axis.param, hb]⟩
  let c := Real.sqrt (dot b b)
  have hpos : 0 < dot b b := by
    by_contra! h
    apply hb
    unfold dot at h
    ext <;> change _ = (0:ℝ) <;> nlinarith [sq_nonneg b.1, sq_nonneg b.2.1, sq_nonneg b.2.2]
  have hc : c ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : c^2 = dot b b := Real.sq_sqrt hpos.le
  let d : Axis := ⟨c⁻¹ • b, by
    rw [dot_scal, dot_scale', ← hsq]
    field_simp⟩
  refine ⟨d, Real.arsinh (-c), ?_⟩
  rw [Axis.param, Real.sinh_arsinh, neg_neg]
  exact smul_inv_smul₀ hc b

theorem spatial_factor (a : Last.Proper) :
    ∃ (d : Axis) (t : ℝ) (k : Last.Proper), Spatial k ∧
      Frame.mulLin (axisBoost d t) k = a := by
  let p := Last.pos.symm (a.val.val timeUnit)
  have he : Last.pos p = a.val.val timeUnit := Last.pos.apply_symm_apply _
  have hf : Last.pos p ∈ Last.futureSet := by
    rw [he, a.property.2.2]
    exact unit_future
  have ht : 0 ≤ p.1 := ((Last.pos_future p).mp hf).1
  have hm : mink p p = 1 := by
    rw [← Last.square_pos, he, a.property.2.1, square_unit]
  have hs : p.1 = γ p.2 := by
    rw [γ, show 1 + dot p.2 p.2 = p.1 ^ 2 by unfold mink at hm; nlinarith]
    exact (Real.sqrt_sq ht).symm
  obtain ⟨d,t,hd⟩ := param_surjective p.2
  let b := axisBoost d t
  have hu : b.val.val timeUnit = a.val.val timeUnit := by
    rw [axis_column, hd, ← hs]
    exact he
  refine ⟨d,t,Frame.mulLin (Frame.invLin b) a,?_,?_⟩
  · change (b.val⁻¹).val (a.val.val timeUnit) = timeUnit
    rw [← hu, Frame.undo']
  · exact Subtype.ext (show b.val * (b.val⁻¹ * a.val) = a.val by rw [← mul_assoc, mul_inv_cancel, one_mul])

end TensorOS
