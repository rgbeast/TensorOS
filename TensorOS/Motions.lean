module

public import TensorOS.Transport
public import TensorOS.EuclideanTests

@[expose] public section

/-!
# Proper Euclidean motions of compact tests

We need explicit transformed tests. Quantifying over pairs of tests
related by a change of variables would not suffice unless such a pair
can actually be constructed in the zero-diagonal domain.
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
open MeasureTheory
open scoped ContDiff
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {U : Mat}

lemma contDiff_move (U : Mat) (v : Point) : ContDiff ℝ ∞ (@move n U v) := by
  unfold move
  apply contDiff_pi.mpr
  intro k
  exact ((toLin' U).toContinuousLinearMap.contDiff.comp (contDiff_apply ℝ (fun _ => Point) k)).add contDiff_const

def motion (h : Rotation U) (v : Point) (n : ℕ) : Events n ≃ₜ Events n where
  toFun := move U v
  invFun y k := Uᵀ *ᵥ (y k - v)
  left_inv x := by
    funext k
    simp only [move, add_sub_cancel_right, mulVec_mulVec, h.1, one_mulVec]
  right_inv y := by
    funext k
    simp only [move, mulVec_mulVec, mul_eq_one_comm.mp h.1, one_mulVec, sub_add_cancel]
  continuous_toFun := (contDiff_move U v).continuous
  continuous_invFun := by
    refine continuous_pi fun k => (toLin' Uᵀ).continuous_of_finiteDimensional.comp ?_
    exact (continuous_apply k).sub continuous_const

lemma motion_symm_smooth (h : Rotation U) (v : Point) (n : ℕ) :
    ContDiff ℝ ∞ (motion h v n).symm := by
  change ContDiff ℝ ∞ (fun y : Events n => fun k => Uᵀ *ᵥ (y k - v))
  refine contDiff_pi.mpr fun k => (toLin' Uᵀ).toContinuousLinearMap.contDiff.comp ?_
  exact (contDiff_apply ℝ (fun _ => Point) k).sub contDiff_const

lemma motion_symm_injective (h : Rotation U) (v : Point) {y : Events n}
    (hy : Injective ((motion h v n).symm y)) : Injective y := by
  intro i j he
  apply hy
  change Uᵀ *ᵥ (y i - v) = Uᵀ *ᵥ (y j - v)
  rw [he]

lemma rotation_volume (h : Rotation U) : MeasurePreserving (fun x : Point => U *ᵥ x) := by
  change MeasurePreserving (toLin' U)
  have he : LinearMap.det (toLin' U) = 1 := (LinearMap.det_toLin' U).trans h.2
  refine ⟨(toLin' U).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (he.trans_ne one_ne_zero), he]
  simp

lemma motion_volume (h : Rotation U) (v : Point) (n : ℕ) :
    MeasurePreserving (motion h v n) :=
  (measurePreserving_add_right volume (fun _ : Fin n => v)).comp
    (volume_preserving_pi (ι := Fin n) (α' := fun _ => Point) (β' := fun _ => Point)
      (f := fun _ x => U *ᵥ x) fun _ => rotation_volume h)

def push (h : Rotation U) (v : Point) (f : ZeroTest n)
    (hc : HasCompactSupport ⇑f.val) (hs : ∀ x ∈ tsupport ⇑f.val, Injective x) : ZeroTest n :=
  let a := motion h v n
  let b : Test n := (hc.comp_homeomorph a.symm).toSchwartzMap
    ((f.val.smooth _).comp (motion_symm_smooth h v n))
  ⟨b, flat_off fun _ hy => motion_symm_injective h v
    (hs _ (tsupport_comp_subset_preimage f.val a.symm.continuous hy))⟩

variable (h : Rotation U) (v : Point) (f : ZeroTest n)
    (hc : HasCompactSupport ⇑f.val) (hs : ∀ x ∈ tsupport ⇑f.val, Injective x)

lemma push_apply (x : Events n) : (push h v f hc hs).val (move U v x) = f.val x :=
  congrArg f.val ((motion h v n).symm_apply_apply x)

lemma push_compact : HasCompactSupport ⇑(push h v f hc hs).val :=
  hc.comp_homeomorph (motion h v n).symm

lemma push_support {V : Set (Events n)} (he : ∀ x ∈ tsupport ⇑f.val, move U v x ∈ V) :
    tsupport ⇑(push h v f hc hs).val ⊆ V := by
  intro y hy
  have hpre := tsupport_comp_subset_preimage f.val (motion h v n).symm.continuous hy
  have he' : motion h v n ((motion h v n).symm y) ∈ V := he _ hpre
  rwa [Homeomorph.apply_symm_apply] at he'

lemma push_pair (A : Events n → ℂ) :
    (∫ y, A y * (push h v f hc hs).val y) = ∫ x, A (move U v x) * f.val x := by
  rw [← (motion_volume h v n).integral_comp (motion h v n).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (A (move U v x) * ·) (push_apply h v f hc hs x)

end TensorOS
