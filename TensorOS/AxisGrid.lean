module

public import TensorOS.SmallRotations

@[expose] public section

/-!
# An integer grid of separating directions

A slab of width less than one lattice step in a maximal coordinate
excludes at most a fraction 1/(N+1) of the four-dimensional grid.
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
variable {N : ℕ}

abbrev Grid (N : ℕ) := Fin 4 → Fin (N+1)

def point (u : Grid N) : Point := fun j => (u j).val

lemma size (u : Grid N) : ‖point u‖ ≤ (N : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,point,abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ (u i).isLt

lemma maximal (v : Point) : ∃ a, |v a| = ‖v‖ := by
  obtain ⟨a,_,h⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|) Finset.univ_nonempty
  exact ⟨a,(norm_le_pi_norm v a).antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg (v a))).mpr fun j => h j (Finset.mem_univ _))⟩

lemma integer_gap (u w : Grid N) (a : Fin 4) (h : u a ≠ w a) :
    1 ≤ |point u a - point w a| := by
  rcases lt_or_gt_of_ne h with e | e
  · have hs : ((u a).val : ℝ) + 1 ≤ (w a).val := by exact_mod_cast e
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    unfold point
    linarith
  · have hs : ((w a).val : ℝ) + 1 ≤ (u a).val := by exact_mod_cast e
    apply le_trans _ (le_abs_self _)
    unfold point
    linarith

def bad (N : ℕ) (v : Point) : Finset (Grid N) :=
  Finset.univ.filter fun u => 2 * |point u ⬝ᵥ v| < ‖v‖

lemma projected {u w : Grid N} {a : Fin 4} (v : Point)
    (h : (fun j => u (a.succAbove j)) = fun j => w (a.succAbove j)) :
    point u ⬝ᵥ v - point w ⬝ᵥ v = (point u a - point w a) * v a := by
  rw [← sub_dotProduct, dotProduct, Fin.sum_univ_succAbove _ a]
  have he (j) : (point u - point w) (a.succAbove j) = 0 := by
    simp only [Pi.sub_apply,point,show u (a.succAbove j) = w (a.succAbove j) from congrFun h j,
      sub_self]
  simp [he]

/-- For a fixed vector, at most one value of the largest coordinate
is lost per fiber of the projection onto the other three coordinates. -/
lemma bad_card (N : ℕ) (v : Point) : (bad N v).card ≤ (N+1)^3 := by
  obtain ⟨a,ha⟩ := maximal v
  let proj : Grid N → (Fin 3 → Fin (N+1)) := fun u j => u (a.succAbove j)
  suffices h : InjOn proj (bad N v) by
    have k := Finset.card_le_card_of_injOn (s := bad N v) (t := Finset.univ) proj
      (fun _ _ => Finset.mem_univ _) h
    simpa [Fintype.card_fun] using k
  intro u hu w hw he
  funext i
  by_cases hia : i = a
  · subst i
    by_contra hne
    have hp := projected (a := a) v he
    have hi : ‖v‖ ≤ |point u ⬝ᵥ v - point w ⬝ᵥ v| := by
      rw [hp,abs_mul,ha]
      exact le_mul_of_one_le_left (norm_nonneg _) (integer_gap u w a hne)
    have h₁ := (Finset.mem_filter.mp hu).2
    have h₂ := (Finset.mem_filter.mp hw).2
    linarith [hi.trans (abs_sub _ _)]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hia
  exact congrFun he j

/-- One unnormalized direction works for an arbitrary finite list,
including zero vectors and repetitions. -/
theorem select {ι : Type} [Fintype ι] (v : ι → Point) :
    ∃ y : Point, ‖y‖ ≤ (Fintype.card ι : ℝ) ∧ ∀ j, ‖v j‖ ≤ 2 * |y ⬝ᵥ v j| := by
  classical
  let n := Fintype.card ι
  let s := Finset.univ.biUnion (fun j => bad n (v j))
  have hs : s.card ≤ n * (n+1)^3 := by
    simpa only [Finset.card_univ] using
      Finset.card_biUnion_le_card_mul (Finset.univ : Finset ι)
        (fun j => bad n (v j)) ((n+1)^3) (fun j _ => bad_card _ _)
  have hc : n * (n+1)^3 < (Finset.univ : Finset (Grid n)).card := by
    simp only [Grid,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    rw [show (n + 1)^4 = (n + 1) * (n + 1)^3 from pow_succ' _ 3]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) (by positivity)
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card (hs.trans_lt hc)
  refine ⟨point u,size u,fun j => ?_⟩
  by_contra! hh
  exact hu (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩)

end AxisGrid

end TensorOS
