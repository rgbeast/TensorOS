module

public import TensorOS.OrthogonalParity

@[expose] public section

/-!
# Tensor coordinates adapted to a prescribed reflection parity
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

def sign (k : Fin 4) : ℝ := if k = 0 then -1 else 1

structure Action (m : ℕ) where
  D : Proper4 → Fin m → Fin m → ℝ
  sign : Fin m → ℝ
  square : ∀ i, sign i * sign i = 1
  unit : ∀ i j, D 1 i j = if i = j then 1 else 0
  mul : ∀ R U i j, D (R*U) i j = ∑ l, D R i l * D U l j
  cont : ∀ i j, Continuous (fun R => D R i j)
  equiv : ∀ R i j, sign j * D (mirror R) i j = sign i * D R i j

namespace Action

variable (A : Action m)

def phase (j : Fin m) (U : Group4) : ℝ := if 0 < U.val.det then 1 else A.sign j

def column (j : Fin m) : C(Group4,Fin m → ℝ) :=
  ⟨fun U i => A.D (pos U) i j * A.phase j U,
    continuous_pi (fun i => ((A.cont i j).comp pos_continuous).mul
      (locally_constant continuous_subtype_val.matrix_det det_ne_zero
        continuous_const continuous_const))⟩

lemma column_one (j i : Fin m) : A.column j 1 i = if i = j then 1 else 0 := by
  change A.D (pos (inc 1)) i j * (if 0 < (1:Mat).det then 1 else A.sign j) = _
  simp [pos_inc,A.unit]

def act (R : Proper4) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (Matrix.toLin' (A.D R)).toContinuousLinearMap

def reversal : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (Matrix.toLin' (Matrix.diagonal A.sign)).toContinuousLinearMap

lemma act_apply (R : Proper4) (v : Fin m → ℝ) (i : Fin m) :
    A.act R v i = ∑ l, A.D R i l * v l := rfl

lemma reversal_apply (v : Fin m → ℝ) (i : Fin m) :
    A.reversal v i = A.sign i * v i := Matrix.mulVec_diagonal A.sign v i

lemma column_act (j : Fin m) (R : Proper4) (U : Group4) :
    A.act R (A.column j U) = A.column j (inc R * U) := by
  funext i
  rw [act_apply]
  change (∑ l, A.D R i l * (A.D (pos U) l j * A.phase j U)) =
    A.D (pos (inc R*U)) i j * A.phase j (inc R*U)
  simp only [phase,det_left,pos_mul,A.mul,Finset.sum_mul,mul_assoc]

lemma column_reversal (j : Fin m) (U : Group4) :
    A.reversal (A.column j U) = A.column j (J * U) := by
  funext i
  rw [reversal_apply]
  change A.sign i * (A.D (pos U) i j * A.phase j U) =
    A.D (pos (J*U)) i j * A.phase j (J*U)
  rw [pos_mirror,← mul_assoc,← A.equiv]
  rcases det_sign U with h | h
  · norm_num [phase,J_det,h,mul_comm]
  norm_num [phase,J_det,h]
  rw [mul_right_comm,A.square,one_mul]

def weights (j : Fin m) (b a : Tuple n) : Fin m → ℝ := coefficient (A.column j) a b

theorem transform (j : Fin m) (b a : Tuple n) (R : Proper4) (i : Fin m) :
    (∑ v, coordinate v a (inc R) * A.weights j b v i) =
      ∑ l, A.D R i l * A.weights j b a l := by
  have h := congrFun (intertwine (A.column j) a b (inc R) (A.act R) (A.column_act j R)) i
  rw [act_apply,Finset.sum_apply] at h
  exact h.symm

lemma diag (v a : Tuple n) :
    coordinate v a J = if v = a then ∏ k, Cartesian.sign (a k) else 0 := by
  by_cases h : v = a
  · subst v
    simp [coordinate,J,CompactOS.reversal,Cartesian.sign]
  rw [ite_eq_right h]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ k) (diagonal_apply_ne _ hk)

theorem signed (j : Fin m) (b a : Tuple n) (i : Fin m) :
    A.sign i * A.weights j b a i = (∏ k, Cartesian.sign (a k)) * A.weights j b a i := by
  have h := congrFun (intertwine (A.column j) a b J A.reversal (A.column_reversal j)) i
  rw [reversal_apply,Finset.sum_apply] at h
  simpa only [weights,Pi.smul_apply,smul_eq_mul,diag,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] using h

theorem enough (j : Fin m) :
    ∃ (q : ℕ) (a : Fin q → DegreePair) (c : Fin q → ℝ),
      ∀ i, (∑ k, c k * A.weights j (a k).right (a k).left i) = if i = j then 1 else 0 := by
  obtain ⟨q,a,c,h⟩ := expansion (A.column j) 1
  refine ⟨q,a,c,fun i => ?_⟩
  have e := congrFun h i
  rw [Finset.sum_apply,column_one] at e
  exact e

end Action

end TensorOS.Cartesian
