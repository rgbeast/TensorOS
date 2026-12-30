module

public import TensorOS.RotationFlow
public import TensorOS.Spacing

@[expose] public section

/-!
# Choosing an ordered time coordinate for a finite family of events

Small plane rotations break the ties one at a time. Compactness of
the space of finite tuples of unit vectors makes the separation
constant independent of the configuration.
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
namespace Separated
variable {n : ℕ} {x : Events n} {δ : ℝ}
variable {ι : Type} {U V : Mat}

lemma multiply (h : Rotation U) (k : Rotation V) : Rotation (U * V) := by
  refine ⟨?_,by rw [Matrix.det_mul,h.2,k.2,one_mul]⟩
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ U V,h.1,one_mul,k.1]

lemma image_ne {x : Point} (h : Rotation U) (hx : x ≠ 0) : U *ᵥ x ≠ 0 := by
  intro he
  apply hx
  rw [← one_mulVec x,← h.1,← mulVec_mulVec,he,mulVec_zero]

lemma turned (d : Axis) (s : ℝ) (x : Point) :
    (tilt d s *ᵥ x) 0 = Real.cos s * x 0 + Real.sin s * Boost.proj d x := by
  rw [Boost.tilt_point]
  simp;ring

lemma break_tie {x : Point} (hx : x ≠ 0) (ht : x 0 = 0) :
    ∃ d : Axis, ∀ᶠ s : ℝ in 𝓝[>] 0, (tilt d s *ᵥ x) 0 ≠ 0 := by
  have hp : 0 < square x := by
    by_contra! h
    apply hx
    simp [square,spaceSq,Fin.sum_univ_three,ht] at h
    apply Boost.point_ext ht
    change (x 1,x 2,x 3) = ((0:ℝ),(0:ℝ),(0:ℝ))
    simp only [Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩
    all_goals nlinarith [sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]
  obtain ⟨d,hd,_⟩ := spacelike_axis hp
  refine ⟨d,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos)]
    with s hs hu
  rw [turned,ht,mul_zero,zero_add]
  exact (mul_pos (Real.sin_pos_of_pos_of_lt_pi hs hu) hd).ne'

theorem distinct (w : ι → Point) (hw : ∀ i, w i ≠ 0) (s : Finset ι) :
    ∃ U : Mat, Rotation U ∧ ∀ i ∈ s, (U *ᵥ w i) 0 ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp [Rotation],by simp⟩
  | @insert k s _ ih =>
    obtain ⟨U,hU,h⟩ := ih
    by_cases ht : (U *ᵥ w k) 0 = 0
    · obtain ⟨d,hd⟩ := break_tie (image_ne hU (hw k)) ht
      have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ s, (tilt d t *ᵥ U *ᵥ w i) 0 ≠ 0 := by
        apply (eventually_all_finite s.finite_toSet).mpr
        intro i hi
        have hc : Continuous (fun t => (tilt d t *ᵥ U *ᵥ w i) 0) := by
          simp only [turned]
          fun_prop
        exact hc.continuousAt.eventually_ne (by simpa using h i hi)
      obtain ⟨t,ht,hs⟩ := (hd.and (he.filter_mono nhdsWithin_le_nhds)).exists
      refine ⟨tilt d t * U,multiply (tilt_proper _ _) hU,fun j hj => ?_⟩
      rw [← mulVec_mulVec]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ht
      exact hs _ hj
    exact ⟨U,hU,fun j hj => by rcases Finset.mem_insert.mp hj with rfl|hj;exact ht;exact h _ hj⟩

end Separated

end TensorOS
