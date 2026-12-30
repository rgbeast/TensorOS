module

public import TensorOS.AxisAnalyticity
public import TensorOS.SmallRotations

@[expose] public section

/-!
# A basis of time directions from four nearby proper rotations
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
namespace View
variable {n : ℕ} {q : ℝ}

abbrev Slots (n : ℕ) := Fin n × Fin 4

def synth (q : ℝ) (n : ℕ) : (Slots n → ℝ) →L[ℝ] Events n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t j => ∑ k, t (j,k) • ray (turn q k)
    map_add' := by
      intro x y
      funext j
      simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      funext j
      simp [Finset.smul_sum,mul_smul] }

def read (q : ℝ) (n : ℕ) : Events n →L[ℝ] (Slots n → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x a =>
      if a.2 = 0 then x a.1 0 - Real.cos (Real.arcsin q) * ∑ k : Fin 3, x a.1 k.succ / q
      else x a.1 a.2 / q
    map_add' := by
      intro x y
      funext a
      simp only [Pi.add_apply,add_div,Finset.sum_add_distrib]
      split <;> ring
    map_smul' := by
      intro c x
      funext a
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_div_assoc,← Finset.mul_sum]
      split <;> ring }

theorem synth_read (hq : 0 < q) (hu : q ≤ 1) (x : Events n) :
    synth q n (read q n x) = x := by
  funext j k
  change (∑ l : Fin 4, (read q n x) (j,l) • ray (turn q l)) k = _
  rw [Fin.sum_univ_succ,ray_zero,Pi.add_apply,Finset.sum_apply]
  simp_rw [ray_succ hq.le hu]
  cases k using Fin.cases with
  | zero =>
    simp [read,axis,← Finset.sum_mul]
    ring
  | succ k =>
    simp [read,axis,Pi.single_apply,Fin.succ_inj]
    field_simp

lemma synth_axis (q : ℝ) (k : Fin n) (l : Fin 4) (s : ℝ) (j : Fin n) :
    synth q n (Cross.axis (k,l) s) j = if j = k then s • ray (turn q l) else 0 := by
  by_cases h : j = k <;> simp [synth,Cross.axis,h,ite_smul]

lemma move_axis (q : ℝ) (x : Events n) (k : Fin n) (l : Fin 4) (s : ℝ) (j : Fin n) :
    move (turn q l) 0 (x + synth q n (Cross.axis (k,l) s)) j =
    move (turn q l) 0 x j + time (Cross.axis k s j) := by
  have he := (proper q l).transpose.1
  rw [transpose_transpose] at he
  simp only [move,Pi.add_apply,synth_axis,mulVec_add,add_zero]
  by_cases hj : j = k
  · simp only [Cross.axis,hj,ite_true,ray,mulVec_smul,mulVec_mulVec,he,one_mulVec]
    congr 1
    ext a
    by_cases ha : a = 0 <;> simp [time,ha]
  simp [Cross.axis,hj]

end View

end TensorOS
