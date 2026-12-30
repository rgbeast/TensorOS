module

public import TensorOS.Packets
public import TensorOS.ComplexRotation

@[expose] public section

/-!
# The alternating tensor and the pseudoscalar Wick convention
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


namespace TensorOS.Orientation

open Wightman.Multiplet (multiplier)
open Equiv (Perm)
open Finset

/-- Euclidean orientation. The tuple (0,1,2,3) has positive sign. -/
def volume (u : Fin 4 → Fin 4) : ℝ := ((1 : Mat).submatrix id u).det

lemma unit : volume id = 1 := by simp [volume]

lemma bijective {u : Fin 4 → Fin 4} (h : volume u ≠ 0) : Bijective u := by
  rw [← Finite.injective_iff_bijective]
  intro i j he
  by_contra hn
  apply h
  apply Matrix.det_zero_of_column_eq hn
  intro k
  exact congrArg ((1 : Mat) k) he

lemma abs {u : Fin 4 → Fin 4} (h : volume u ≠ 0) : |volume u| = 1 := by
  let p := Equiv.ofBijective u (bijective h)
  change |((1 : Mat).submatrix id p).det| = 1
  rw [Matrix.det_permute',Matrix.det_one,mul_one,abs_unit_intCast]

lemma bound (u : Fin 4 → Fin 4) : |volume u| ≤ 1 := by
  by_cases hu : volume u = 0
  · simp [hu]
  exact (abs hu).le

lemma time_sign {u : Fin 4 → Fin 4} (h : volume u ≠ 0) :
    (∏ k, signIndex (u k)) = -1 := by
  refine ((Equiv.ofBijective u (bijective h)).prod_comp signIndex).trans ?_
  simp [signIndex]

lemma wick_phase {u : Fin 4 → Fin 4} (h : volume u ≠ 0) :
    (∏ k, multiplier (u k)) = Complex.I := by
  refine ((Equiv.ofBijective u (bijective h)).prod_comp multiplier).trans ?_
  simp [multiplier]

/-- Expand the determinant in the columns of the second matrix. -/
lemma columns {J K : Type} [Fintype J] [DecidableEq J] [CommRing K]
    (U V : Matrix J J K) :
    (∑ b : J → J, (∏ k, V (b k) k) * (U.submatrix id b).det) = (U * V).det := by
  simp only [Matrix.det_apply',Matrix.mul_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ,
    Matrix.submatrix_apply,id_eq]
  rw [Finset.sum_comm]
  simp only [prod_mul_distrib,mul_comm,mul_assoc]

theorem transform (U : Mat) (u : Fin 4 → Fin 4) :
    (∑ b : Fin 4 → Fin 4, (∏ k, U (b k) (u k)) * volume b) = U.det * volume u := by
  unfold volume
  rw [← Matrix.det_mul]
  have hu : U * (1 : Mat).submatrix id u = U.submatrix id u :=
    Matrix.mul_submatrix_one (Equiv.refl _) u U
  rw [hu,← Matrix.one_mul (U.submatrix id u),← columns]
  rfl

theorem rotation (U : Mat) (h : Rotation U) (u : Fin 4 → Fin 4) :
    (∑ b : Fin 4 → Fin 4, (∏ k, (U (b k) (u k) : ℂ)) * (volume b : ℂ)) = (volume u : ℂ) := by
  have he := transform U u
  rw [h.2,one_mul] at he
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod] using
    congrArg Complex.ofReal he

end TensorOS.Orientation
