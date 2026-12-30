module

public import TensorOS.AxisGrid
public import TensorOS.CoordinatePlanes
public import TensorOS.OrderingCharts

@[expose] public section

/-!
# An explicit time gap after a proper rotation and a permutation

The bound uses the full list of ordered pairs to include arity one
without a separate nonempty-difference condition.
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

namespace AxisGrid

/-- Align a direction with the time axis by proper rotations. -/
lemma align (y : Point) (s : Finset (Fin 3)) :
    ∃ U : Mat, Rotation U ∧ ∀ j ∈ s, (U *ᵥ y) (Fin.succ j) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,⟨by simp,by simp⟩,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨V,hV,hz⟩ := ih
    obtain ⟨t,ht⟩ := Planes.clear a (V *ᵥ y)
    refine ⟨Planes.turn a t * V,Separated.multiply (Planes.proper _ _) hV,?_⟩
    rw [← mulVec_mulVec]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | he
    · exact ht
    · rw [Planes.rest (show j ≠ a by rintro rfl; exact ha he)]
      exact hz j he

lemma pairing {U : Mat} (hU : Rotation U) {y : Point}
    (hz : ∀ j ∈ (Finset.univ : Finset (Fin 3)), (U *ᵥ y) (Fin.succ j) = 0) (x : Point) :
    y ⬝ᵥ x = (U *ᵥ y) 0 * (U *ᵥ x) 0 := by
  have h : (U *ᵥ y) ⬝ᵥ (U *ᵥ x) = y ⬝ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hU.1,one_mulVec]
  rw [← h,dotProduct,Fin.sum_univ_succ]
  simp [hz]

/-- The reciprocal projection cost is at most eight times the number
of vectors. There is no compactness constant depending on the list. -/
theorem project {ι : Type} [Fintype ι] (v : ι → Point) :
    ∃ U : Mat, Rotation U ∧ ∀ j, ‖v j‖ ≤ 8 * Fintype.card ι * |(U *ᵥ v j) 0| := by
  obtain ⟨y,hy,h⟩ := select v
  obtain ⟨U,hU,hz⟩ := align y Finset.univ
  have ht : |(U *ᵥ y) 0| ≤ 4 * (Fintype.card ι : ℝ) :=
    (norm_le_pi_norm _ _).trans ((hU.mul_bound _).trans (by gcongr))
  refine ⟨U,hU,fun j => (h j).trans ?_⟩
  rw [pairing hU hz,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (abs_nonneg _)

end AxisGrid

namespace Separated.Chart

/-- A quantitative version of `uniform_order` for positive arity. -/
theorem quantitative {n : ℕ} (hn : 0 < n) (x : Events n) {δ : ℝ} (hx : Spacing x δ) :
    ∃ p : Chart n, ordered (δ / (8 * (n:ℝ)^2)) (p.place x) := by
  obtain ⟨U,hU,he⟩ := AxisGrid.project (fun k : Fin n × Fin n => x k.1 - x k.2)
  let t (j : Fin n) := (U *ᵥ x j) 0
  let σ := Tuple.sort t
  refine ⟨⟨U,hU,σ⟩,fun i j hij => ?_⟩
  have hm : t (σ i) ≤ t (σ j) := Tuple.monotone_sort t hij.le
  have hh := (hx.pair _ _ (σ.injective.ne hij.ne')).trans (he (σ j,σ i))
  rw [mulVec_sub,Pi.sub_apply,abs_of_nonneg (sub_nonneg.mpr hm)] at hh
  rw [place_apply,place_apply,div_le_iff₀ (by positivity),mul_comm]
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq] using hh

end Separated.Chart

end TensorOS
