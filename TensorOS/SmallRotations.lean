module

public import TensorOS.Tilt
public import TensorOS.ReflectionGeometry

@[expose] public section

/-!
# Four nearby proper rotations that resolve every real frequency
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
namespace Rotation
variable {U : Mat}

lemma transpose (h : Rotation U) : Rotation Uᵀ := by
  rw [Rotation,Matrix.transpose_transpose,Matrix.det_transpose]
  exact ⟨mul_eq_one_comm.mp h.1,h.2⟩

lemma entry (h : Rotation U) (i j : Fin 4) : |U i j| ≤ 1 := by
  have he : (∑ k, U k j * U k j) = 1 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] using
      congrArg (fun A => A j j) h.1
  have hb := Finset.single_le_sum (s := Finset.univ)
    (f := fun k => U k j * U k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [he] at hb
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

lemma mul_bound (h : Rotation U) (x : Point) : ‖U *ᵥ x‖ ≤ 4 * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    ‖∑ j, U i j * x j‖ ≤ ∑ _ : Fin 4, 1 * ‖x‖ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans
        (mul_le_mul (h.entry i j) (norm_le_pi_norm x j) (norm_nonneg _) zero_le_one)
    _ = _ := by simp

end Rotation

namespace View
variable {q : ℝ}

def direction (j : Fin 3) : Axis :=
  ⟨(if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0),
    by fin_cases j <;> norm_num [Pairing.dot]⟩

def turn (q : ℝ) : Fin 4 → Mat :=
  Fin.cases 1 (fun j => tilt (direction j) (Real.arcsin q))

lemma proper (q : ℝ) (j : Fin 4) : Rotation (turn q j) := by
  cases j using Fin.cases
  · simp [turn,Rotation]
  · simpa only [turn,Fin.cases_succ] using tilt_proper (direction _) (Real.arcsin q)

def axis (j : Fin 4) : Point := Pi.single j 1
def ray (U : Mat) := Uᵀ *ᵥ time 1

lemma ray_apply (U : Mat) (i : Fin 4) : ray U i = U 0 i := by
  simp [ray,mulVec,dotProduct,time]

@[simp] lemma ray_zero (q : ℝ) : ray (turn q 0) = axis 0 := by
  funext i
  simp [ray_apply,turn,Matrix.one_apply,axis,Pi.single_apply,eq_comm]

lemma ray_succ (hq : 0 ≤ q) (hu : q ≤ 1) (j : Fin 3) :
    ray (turn q j.succ) =
      Real.cos (Real.arcsin q) • axis 0 + q • axis j.succ := by
  funext i
  have ht := Real.sin_arcsin (by linarith : -1 ≤ q) hu
  simp only [ray_apply,turn,Fin.cases_succ,tilt_value,Pol.turn,Pol.changePlane,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [axis,Pol.proj,Pol.E0,Pol.E,unitVec,direction,-Complex.ofReal_sin,-Complex.ofReal_cos,ht]

lemma time_eq (U : Mat) (x : Point) : (U *ᵥ x) 0 = dotProduct (ray U) x := by
  simp [mulVec,dotProduct,ray_apply]

lemma perturbed (hq : 0 ≤ q) (hu : q ≤ 1) (j : Fin 4) (x : Point) :
    |(turn q j *ᵥ x) 0 - x 0| ≤ 2*q*‖x‖ := by
  rw [time_eq]
  cases j using Fin.cases with
  | zero =>
    rw [ray_zero,axis,single_dotProduct,one_mul,sub_self,abs_zero]; positivity
  | succ j =>
    let c := Real.cos (Real.arcsin q)
    have hc : |c-1| ≤ q := by
      have hs := Real.sin_arcsin (by linarith : -1 ≤ q) hu
      have he := Real.sin_sq_add_cos_sq (Real.arcsin q)
      rw [hs] at he
      unfold c
      exact abs_le.mpr ⟨by nlinarith [Real.cos_arcsin_nonneg q],by nlinarith⟩
    rw [ray_succ hq hu,add_dotProduct,smul_dotProduct,smul_dotProduct,axis,axis,
      single_dotProduct,single_dotProduct,one_mul,one_mul,smul_eq_mul,smul_eq_mul,
      show c*x 0 + q*x j.succ - x 0 = (c-1)*x 0 + q*x j.succ by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hq,two_mul,add_mul]
    exact add_le_add (mul_le_mul hc (norm_le_pi_norm x 0) (abs_nonneg _) hq)
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm x j.succ) hq)

end View

end TensorOS
