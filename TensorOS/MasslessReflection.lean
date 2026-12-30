module

public import TensorOS.MasslessSpinor
public import TensorOS.WickPositive

@[expose] public section

/-!
# Reflection positivity of the four-dimensional massless covariance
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

lemma positive_integral {Y X : Type} [MeasureSpace X]
    (K : X → Y → Y → ℂ) (h : ∀ t, MatrixPositive (K t))
    (hi : ∀ i j, Integrable (fun t : X => K t i j)) :
    MatrixPositive (fun i j => ∫ t, K t i j) := by
  intro α s p c
  let D := fun t => ∑ i ∈ s, ∑ j ∈ s, conj (c i)*c j * K t (p i) (p j)
  have hn (t) : 0 ≤ (D t).re ∧ ((D t).re : ℂ) = D t := by
    obtain ⟨r,hr,he⟩ := h t s p c
    change D t = (r : ℂ) at he
    rw [he,Complex.ofReal_re]
    exact ⟨hr,rfl⟩
  refine ⟨∫ t, (D t).re,integral_nonneg fun t => (hn t).1,?_⟩
  rw [← integral_complex_ofReal]
  simp_rw [(hn _).2]
  have hh (i j : α) : Integrable (fun t => conj (c i)*c j * K t (p i) (p j)) :=
    (hi (p i) (p j)).const_mul _
  unfold D
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hh i j)]
  simp only [integral_const_mul]

abbrev Upper := {x : Point // 0 < x 0}
def reflected (x y : Upper) := covariance (reflect x.val) y.val

namespace Spinor

lemma positive_time (x y : Upper) : 0 < (y.val - reflect x.val) 0 := by
  change 0 < y.val 0 - -x.val 0
  rw [sub_neg_eq_add]
  exact add_pos y.property x.property

theorem reflected_positive : Positive reflected := by
  let K (u v : Pair) (x y : Upper) := wave (y.val - reflect x.val) u v
  have h (u v : Pair) : MatrixPositive (K u v) := by
    apply matrix_of_vectors (fun x => wave x.val u v)
    intro x y
    rw [RCLike.inner_apply,mul_comm]
    exact wave_pair _ _ _ _
  have g (u : Pair) : MatrixPositive (fun x y => ∫ v, K u v x y) :=
    positive_integral (K u) (h u) fun x y => integrable_inner _ (positive_time x y) u
  have p : Positive (fun x y => π^2 * reflected x y) := by
    have he : (fun x y => (↑(π^2 * reflected x y) : ℂ)) =
        fun x y => ∫ u, ∫ v, K u v x y :=
      funext fun x => funext fun y => (evaluate _ (positive_time x y)).symm
    unfold Positive
    rw [he]
    intro α s a c
    exact positive_integral (fun u x y => ∫ v, K u v x y) g
      (fun x y => integrable_outer _ (positive_time x y)) s a c
  have he : reflected = fun x y => (π^2)⁻¹ * (π^2 * reflected x y) := by
    funext x y
    rw [inv_mul_cancel_left₀ (by positivity)]
  rw [he]
  intro α s a c
  exact Positive.scaled (K := fun x y => π^2 * reflected x y) (w := (π^2)⁻¹)
    p (by positivity) s a c

end Spinor

end TensorOS.Gaussian
