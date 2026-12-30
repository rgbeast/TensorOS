module

public import TensorOS.Spacing
public import TensorOS.WickTransfer
public import TensorOS.MasslessReflection
public import TensorWightman.ScalarCore

@[expose] public section

/-!
# Independent massless factors and their reflected point matrices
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


namespace TensorOS.Gaussian

open scoped InnerProductSpace
open MeasureTheory
open Scalar (rank label)
open Separated
variable {n m : ℕ}

def array (x : Events n) (i j : Fin n) := covariance (x i) (x j)
def value (p : ℕ) (x : Events n) := moment (array x) ^ p

/-- Product at each insertion of p distinct free scalar fields. -/
def density (p : ℕ) : Schwinger rank := fun {_} _ x => (value p x : ℂ)

lemma covariance_symm (x y : Point) : covariance x y = covariance y x := by
  unfold covariance radiusSq
  simp only [Pi.sub_apply,sub_sq_comm (y _) (x _)]

lemma covariance_shift (x y v : Point) : covariance (x+v) (y+v) = covariance x y := by
  rw [covariance,add_sub_add_right_eq_sub,covariance]

lemma covariance_rotation {U : Mat} (h : Rotation U) (x y : Point) :
    covariance (U *ᵥ x) (U *ᵥ y) = covariance x y := by
  have he (z : Point) : radiusSq z = z ⬝ᵥ z := by simp [radiusSq,dotProduct,sq]
  rw [covariance,← mulVec_sub,he,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,
    h.1,one_mulVec,covariance,he]

lemma covariance_reflect (x y : Point) :
    covariance (reflect x) (reflect y) = covariance x y := by
  have he (j : Fin 4) : (reflect (y-x) j)^2 = ((y-x) j)^2 := by
    change (if j = 0 then -(y-x) j else (y-x) j)^2 = _
    split <;> simp only [neg_sq]
  simp only [covariance,← map_sub,radiusSq,he]

lemma insert (x : Events n) (y : Events m) :
    moment (array (glue x y)) =
      moment (block (array x) (array y) (fun i j => covariance (reflect (x i)) (y j))) := by
  let e : (Fin n ⊕ Fin m) ≃ Fin (n+m) :=
    (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv
  have hl (i : Fin n) : glue x y (e (.inl i)) = reflect (x i) := by
    simp [e,glue,JointVacuum.join_order]
  have hr (j : Fin m) : glue x y (e (.inr j)) = y j := by
    simp [e,glue,JointVacuum.join_order]
  symm
  apply moment_congr e
  rintro (i|i) (j|j)
  · simp only [block,array,hl,covariance_reflect]
  · simp only [block,array,hl,hr]
  · simp only [block,array,hl,hr]
    exact covariance_symm _ _
  simp only [block,array,hr]

theorem positive (p : ℕ) : MatrixPositive (pointForm (density p)) := by
  let X (a : Word rank) (i : Fin a.size) : Upper := ⟨a.config i,a.positive.2 i⟩
  let H (a : Word rank) := array a.config
  let L (a b : Word rank) := moment (block (H a) (H b) (links X reflected a b))
  have h : Positive L := blocks_positive (D := fun a : Word rank => Fin a.size)
    (K := reflected) X H Spinor.reflected_positive
  have he (a b : Word rank) : pointForm (density p) a b =
      (↑(moment (block (H a) (H b) (links X reflected a b)) ^ p) : ℂ) := by
    have hp : parity a.labels = 1 := by simp [parity,rank]
    rw [pointForm,hp,one_mul,density,value,insert]
    rfl
  intro α s a c
  simp only [he]
  exact Positive.pow (K := L) h p s a c

lemma array_continuous : ContinuousOn (array (n := n)) (clear n) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  by_cases he : j = i
  · subst j
    simp only [array,covariance,sub_self]
    exact continuousOn_const
  have hn (x : Events n) (h : x ∈ clear n) : radiusSq (x j - x i) ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (show x j ≠ x i from fun e => he (h e))
    exact ((sq_pos_of_ne_zero (sub_ne_zero.mpr hk)).trans_le
      (radius_coord (x j - x i) k)).ne'
  exact ContinuousOn.inv₀ (f := fun x : Events n => radiusSq (x j - x i))
    (by unfold radiusSq; fun_prop) hn

theorem continuous (p : ℕ) : ContinuousOn (value (n := n) p) (clear n) :=
  (moment_cont.comp_continuousOn array_continuous).pow p

end TensorOS.Gaussian
