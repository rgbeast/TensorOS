module

public import TensorOS.Frames

@[expose] public section

/-!
# The complex orthogonal group on the Wick slice

Write D for diag(i,1,1,1). If a holomorphic matrix curve is Lorentz
with determinant one on the real axis, then D⁻¹ A D is complex
orthogonal with determinant one everywhere. Hence at any parameter
where this conjugate is real it is a proper Euclidean rotation.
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
open Wightman.Multiplet (multiplier)
open Complex (I)

abbrev CMat := Matrix (Fin 4) (Fin 4) ℂ

def Rotation (U : Mat) : Prop := Uᵀ * U = 1 ∧ U.det = 1

def liftMat : Mat →+* CMat := Complex.ofRealHom.mapMatrix

@[simp] lemma liftMat_apply (U : Mat) (i j : Fin 4) : liftMat U i j = (U i j : ℂ) := rfl

lemma liftMat_injective : Injective liftMat := by
  intro U V h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun A : CMat => A i j) h)

lemma liftMat_transpose (U : Mat) : liftMat Uᵀ = (liftMat U)ᵀ := rfl

lemma liftMat_det (U : Mat) : (liftMat U).det = (U.det : ℂ) :=
  (Complex.ofRealHom.map_det U).symm

def D : CMat := diagonal multiplier
def Dinv : CMat := diagonal fun i => (multiplier i)⁻¹

lemma multiplier_ne (i : Fin 4) : multiplier i ≠ 0 := by
  unfold multiplier
  split <;> simp

lemma inv_right : D * Dinv = 1 := by
  rw [D, Dinv, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (multiplier_ne i)

lemma inv_left : Dinv * D = 1 := mul_eq_one_comm.mp inv_right

lemma D_square : D * D = liftMat metric := by
  rw [D, diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    simp only [diagonal_apply_eq, liftMat_apply, metric, multiplier]
    split <;> simp
  · simp [metric, he]

lemma Dinv_square : Dinv * Dinv = liftMat metric := by
  rw [← D_square]
  have h : D * D * (D * D) = 1 := by rw [D_square, ← map_mul, metric_mul, map_one]
  calc
    _ = Dinv * Dinv * (D * D * (D * D)) := by rw [h, mul_one]
    _ = _ := by simp only [← Matrix.mul_assoc, Matrix.mul_assoc Dinv Dinv D, inv_left, mul_one, one_mul]

def conjugate (A : CMat) := Dinv * A * D

lemma conjugate_entry (A : CMat) (i j : Fin 4) :
    conjugate A i j = (multiplier i)⁻¹ * A i j * multiplier j := by
  rw [conjugate, Dinv, D, mul_diagonal, diagonal_mul]

lemma conjugate_eq {A : CMat} {U : Mat} :
    conjugate A = liftMat U ↔
      ∀ i j, A i j * multiplier j = multiplier i * (U i j : ℂ) := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [conjugate_entry, liftMat_apply, mul_assoc, ← div_eq_inv_mul, div_eq_iff (multiplier_ne i), mul_comm (U i j : ℂ)]

def Special (A : CMat) : Prop :=
  Aᵀ * liftMat metric * A = liftMat metric ∧ A.det = 1

lemma special_real (a : Last.Proper) : Special (liftMat (matrix a)) := by
  obtain ⟨hm,hd,_⟩ := matrix_proper a
  constructor
  · rw [← liftMat_transpose, ← map_mul, ← map_mul, hm]
  · rw [liftMat_det, hd, Complex.ofReal_one]

lemma Special.rotation {A : CMat} (h : Special A) {U : Mat}
    (hu : conjugate A = liftMat U) : Rotation U := by
  constructor
  · apply liftMat_injective
    rw [map_mul, liftMat_transpose, ← hu, map_one]
    have t : Dᵀ = D := diagonal_transpose _
    have v : Dinvᵀ = Dinv := diagonal_transpose _
    have e : D * liftMat metric * D = 1 := by
      rw [← Dinv_square, ← Matrix.mul_assoc, inv_right, one_mul, inv_left]
    rw [conjugate, transpose_mul, transpose_mul, t, v]
    calc
      _ = D * (Aᵀ * (Dinv * Dinv) * A) * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Dinv_square, h.1, e]
  · apply Complex.ofReal_injective
    rw [← liftMat_det, ← hu, conjugate, det_mul, det_mul, h.2, mul_one, ← det_mul,
        inv_left, det_one, Complex.ofReal_one]

def Entire (A : ℂ → CMat) : Prop :=
  ∀ i j, Differentiable ℂ (fun z => A z i j)

lemma Entire.const (A : CMat) : Entire (fun _ => A) := fun _ _ => differentiable_const _

lemma Entire.mul {A B : ℂ → CMat} (h : Entire A) (k : Entire B) :
    Entire (fun z => A z * B z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (fun l _ => (h i l).mul (k l j))

lemma Entire.det {A : ℂ → CMat} (h : Entire A) : Differentiable ℂ (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  apply Differentiable.fun_sum
  intro σ _
  exact (differentiable_const _).mul (Differentiable.fun_finsetProd (fun i _ => h (σ i) i))

lemma real_identity {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (he : ∀ t : ℝ, f t = c) (z : ℂ) : f z = c :=
  (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := c)) isPreconnected_univ (mem_univ (0:ℂ))
    (Forward.real_germ_accumulates (g := fun _ => c) (Eventually.of_forall he)) (mem_univ z)

theorem Entire.special {A : ℂ → CMat} (h : Entire A) (ha : ∀ t : ℝ, Special (A t))
    (z : ℂ) : Special (A z) := by
  have ht : Entire (fun u => (A u)ᵀ) := fun i j => h j i
  have hm := (ht.mul (Entire.const (liftMat metric))).mul h
  exact ⟨Matrix.ext fun i j => real_identity (hm i j)
    (fun t => congrArg (fun B : CMat => B i j) (ha t).1) z,
    real_identity h.det (fun t => (ha t).2) z⟩

end TensorOS
