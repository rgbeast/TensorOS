module

public import TensorOS.Spectators
public import TensorOS.ReflectionGeometry

@[expose] public section

/-!
# Two scales of imaginary times at an adjacent pair

With the second scale set to zero only the selected pair ties. With
both scales positive each ordering has its own point inside its tube.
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
open Forward (Directions)
variable {n : ℕ}

def level (k : Fin (n+1)) (i : Fin (n+2)) : ℕ :=
  if i.val = k.val+1 then k.val else i.val

def heights (k : Fin (n+1)) (δ ε : ℝ) : Events (n+2) :=
  fun i => time (δ * level k i + ε * i.val)

lemma heights_continuous (k : Fin (n+1)) : Continuous (uncurry (heights k)) := by
  apply continuous_pi
  intro i
  exact time_continuous.comp (show Continuous (fun p : ℝ × ℝ => p.1 * level k i + p.2 * i.val)
    by fun_prop)

@[simp] lemma heights_zero (k : Fin (n+1)) : heights k 0 0 = 0 := by
  funext i
  simp [heights]

lemma timelike_time {a b : ℝ} (h : a < b) : Timelike (time b - time a) := by
  simp [Timelike,square,spaceSq,time,sub_pos.mpr h,sq_pos_of_pos
    (sub_pos.mpr h)]

lemma level_lt (k j : Fin (n+1)) (hj : j ≠ k) :
    level k j.castSucc < level k j.succ := by
  simp only [level,Fin.val_succ,Fin.val_castSucc]
  split <;> split <;> omega

lemma level_same (k : Fin (n+1)) : level k k.succ = level k k.castSucc := by simp [level]

theorem heights_tied (k : Fin (n+1)) {δ : ℝ} (hd : 0 < δ) : Tied k (heights k δ 0) := by
  constructor
  · simp only [heights,level_same,zero_mul]
  intro j hj
  apply timelike_time
  simp only [zero_mul,add_zero]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (level_lt k j hj)) hd

theorem heights_inside (k : Fin (n+1)) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    heights k δ ε ∈ Directions (afterFirst (n+2)) := by
  apply directions_succ.mpr
  intro j
  apply timelike_time
  refine add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hd.le)
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by simp)) he)
  by_cases h : j = k
  · subst j
    exact (level_same k).symm.le
  exact (level_lt k j h).le

end TensorOS
