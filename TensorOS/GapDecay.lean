module

public import TensorOS.Modulation
public import TensorOS.Oscillation

@[expose] public section

/-!
# A frequency gain at any one time seam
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
namespace Oscillation
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s m k N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {d τ : ℝ}
namespace Source
variable (a : Packet r) (b : Source r m) (hh : 0 ≤ h)

def placed (j : ℕ) (t : ℝ) (ht : 0 ≤ t) : ZeroTest (a.size+m) :=
  a.pair ((b.packet hh j).later t ht)

lemma step_test (flip : Complex.exp (b.ξ (advance m h)) = -1)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    b.placed a hh (j+1) t ht =
    -b.placed a hh j (t+h) (add_nonneg ht hh) - b.placed a hh j t ht := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  let y := second a.size m x
  let c := conj (a.test (first a.size m x))
  have he (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
      (b.placed a hh k s hs).val x =
        c * b.signal h k (y - advance m s) :=
    reflected_apply _ _ _
  change (b.placed a hh (j+1) t ht).val x = -(b.placed a hh j (t+h) (add_nonneg ht hh)).val x -
    (b.placed a hh j t ht).val x
  rw [he,he,he,b.step flip,advance_add,← sub_sub]
  ring

lemma step_gap (S : Distributions r) (flip : Complex.exp (b.ξ (advance m h)) = -1)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    gap S a (b.packet hh (j+1)) t =
    -gap S a (b.packet hh j) (t+h) - gap S a (b.packet hh j) t := by
  rw [gap_eq _ _ _ ht,gap_eq _ _ _ (add_nonneg ht hh),gap_eq _ _ _ ht]
  let T := S (joined a.labels b.labels)
  change parity a.labels * T (b.placed a hh (j+1) t ht) =
    -(parity a.labels * T (b.placed a hh j (t+h) (add_nonneg ht hh))) -
      parity a.labels * T (b.placed a hh j t ht)
  rw [step_test a b hh flip,map_sub,map_neg,mul_sub,mul_neg]

lemma decay (e : E2 S) (et : E1a S)
    (flip : Complex.exp (b.ξ (advance m h)) = -1)
    (hb : ∀ j ≤ M, reflectionNorm S (b.packet hh j) ≤ C * (L*h)^j)
    (hd : 0 < d) (ht : M*d < τ) :
    ‖gap S a (b.packet hh 0) τ‖ ≤ reflectionNorm S a * C * (L*h+h/d)^M := by
  let F := fun j => (e.hankel et).continuation a (b.packet hh j)
  have ht' : 0 < τ := (by positivity : 0 ≤ M*d).trans_lt ht
  have he (j) : GapBranch S a (b.packet hh j) (F j) := e.one_gap et _ _
  have hf : Estimates F h (reflectionNorm S a * C) (L*h) M := by
    refine ⟨fun j _ => (he j).1,fun j hj z hz => ?_,fun j _ t ht => ?_⟩
    · rw [mul_assoc]
      exact ((he j).2.2 z hz).trans (mul_le_mul_of_nonneg_left (hb j hj) (Real.sqrt_nonneg _))
    · rw [← Complex.ofReal_add,(he _).2.1 _ ht,(he _).2.1 _ (by positivity : 0 < t+h),(he _).2.1 _ ht]
      exact b.step_gap a hh S flip j ht.le
  rw [← (he 0).2.1 _ ht']
  exact hf.decay hh hd ht

end Source
end Oscillation

end TensorOS
