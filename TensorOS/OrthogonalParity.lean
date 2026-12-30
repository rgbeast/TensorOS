module

public import TensorOS.TensorMoments

@[expose] public section

/-!
# The two connected components and time reflection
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

abbrev Proper4 := Matrix.specialOrthogonalGroup (Fin 4) ℝ

def J : Group4 := ⟨CompactOS.reversal,(mem_orthogonalGroup_iff' _ _).mpr
  (by rw [show CompactOS.reversalᵀ = CompactOS.reversal from diagonal_transpose _,
    CompactOS.reversal_sq])⟩

lemma J_sq : J * J = 1 := Subtype.ext CompactOS.reversal_sq

lemma J_det : J.val.det = -1 := by
  change CompactOS.reversal.det = _
  simp [CompactOS.reversal,det_diagonal]

lemma det_sign (U : Group4) : U.val.det = 1 ∨ U.val.det = -1 := by
  apply sq_eq_one_iff.mp
  have h := congrArg Matrix.det ((mem_orthogonalGroup_iff' _ _).mp U.property)
  simpa [det_mul,det_transpose,sq] using h

lemma proper_det (R : Proper4) : R.val.det = 1 := R.property.2

def inc (R : Proper4) : Group4 := ⟨R.val,R.property.1⟩

def mirror (R : Proper4) : Proper4 :=
  ⟨J.val * R.val * J.val,(J * inc R * J).property,by
    change (J.val * R.val * J.val).det = 1
    rw [det_mul,det_mul,J_det,proper_det R]; norm_num⟩

lemma inc_inj : Function.Injective inc := fun _ _ e => Subtype.ext (congrArg (fun U : Group4 => U.val) e)

lemma inc_mul (R S : Proper4) : inc (R*S) = inc R * inc S := rfl

lemma inc_mirror (R : Proper4) : inc (mirror R) = J * inc R * J := rfl

def pos (U : Group4) : Proper4 :=
  ⟨(if 0 < U.val.det then U else U*J).val,(if 0 < U.val.det then U else U*J).property,by
    rcases det_sign U with h | h
    · rw [ite_eq_left (by rw [h];norm_num)]
      exact h
    rw [ite_eq_right (by rw [h];norm_num)]
    change (U.val * J.val).det = 1
    rw [det_mul,h,J_det]
    norm_num⟩

lemma inc_pos (U : Group4) : inc (pos U) = if 0 < U.val.det then U else U*J := rfl

lemma pos_inc (R : Proper4) : pos (inc R) = R := by
  apply inc_inj
  rw [inc_pos,ite_eq_left]
  change 0 < R.val.det
  rw [proper_det R]
  exact one_pos

lemma det_left (R : Proper4) (U : Group4) : (inc R * U).val.det = U.val.det := by
  change (R.val * U.val).det = _
  rw [det_mul,proper_det R,one_mul]

lemma det_right (U : Group4) : (J * U).val.det = - U.val.det := by
  change (J.val * U.val).det = _
  rw [det_mul,J_det,neg_one_mul]

lemma pos_mul (R : Proper4) (U : Group4) : pos (inc R * U) = R * pos U := by
  apply inc_inj
  rw [inc_pos,inc_mul,inc_pos,det_left]
  split <;> simp [mul_assoc]

lemma pos_mirror (U : Group4) : pos (J * U) = mirror (pos U) := by
  apply inc_inj
  rw [inc_pos,inc_mirror,inc_pos,det_right]
  rcases det_sign U with h | h
  · norm_num [h]
  norm_num [h,mul_assoc,J_sq]

lemma locally_constant {X Y : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {p : X → ℝ} (h : Continuous p) (hn : ∀ x, p x ≠ 0)
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => if 0 < p x then f x else g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases (hn x).lt_or_gt with he | he
  · refine hg.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds he)] with y hy
    exact ite_eq_right (not_lt.mpr hy.le)
  refine hf.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds he)] with y hy
  exact ite_eq_left hy

lemma det_ne_zero (U : Group4) : U.val.det ≠ 0 := by
  rcases det_sign U with h|h <;> simp [h]

lemma pos_continuous : Continuous pos := by
  apply continuous_induced_rng.mpr
  change Continuous (fun U : Group4 => (if 0 < U.val.det then U else U * J).val)
  exact continuous_subtype_val.comp
    (locally_constant continuous_subtype_val.matrix_det det_ne_zero continuous_id'
      (continuous_id'.mul continuous_const))

end TensorOS.Cartesian
