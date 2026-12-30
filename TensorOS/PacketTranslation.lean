module

public import TensorOS.Packets
public import TensorOS.WeakCovariance

@[expose] public section

/-!
# Translating the two sides of a reflected pairing

For a left displacement x and a right displacement y, only y minus
the time reflection of x survives. In the time direction this is a sum,
whereas the spatial contribution is a difference.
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
open JointVacuum (translateTest)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {m : ℕ} {S : Distributions r}

def backShift (n m : ℕ) (x : Point) : Events (n+m) :=
  Fin.append (fun _ => 0) (fun _ => x)

lemma backShift_smul (n m : ℕ) (c : ℝ) (x : Point) :
    backShift n m (c • x) = c • backShift n m x := by
  funext k
  cases k using Fin.addCases <;> simp [backShift]

lemma backShift_continuous (n m : ℕ) : Continuous (backShift n m) := by
  apply continuous_pi
  intro k
  cases k using Fin.addCases <;> simp only [backShift, Fin.append_left, Fin.append_right] <;>
    fun_prop

lemma first_back (z : Events (n+m)) (x : Point) :
    first n m (z - backShift n m x) = first n m z := by
  funext i
  simp [first,backShift]

lemma second_back (z : Events (n+m)) (x : Point) :
    second n m (z - backShift n m x) = second n m z - fun _ => x := by
  funext i
  simp [second,backShift]

namespace Packet
variable (a b : Packet r)

lemma pair_shift (x : Point) (hx : 0 ≤ x 0) :
    (a.pair (b.shift x hx)).val =
      translateTest (backShift a.size b.size x) (a.pair b).val := by
  change reflectedProduct a.test (shiftTest x b.test) = _
  apply SchwartzMap.ext
  intro z
  change reflectedProduct a.test (shiftTest x b.test) z =
    reflectedProduct a.test b.test (z - backShift a.size b.size x)
  rw [reflected_apply, reflected_apply, first_back, second_back]
  rfl

lemma shifted_nonneg {x y : Point} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) :
    0 ≤ (y - reflect x) 0 := by
  change 0 ≤ y 0 - -x 0
  linarith

lemma pair_both (x y : Point) (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) (z : Events (a.size+b.size)) :
    ((a.shift x hx).pair (b.shift y hy)).val z =
    (a.pair (b.shift (y-reflect x) (shifted_nonneg hx hy))).val
      (fun k => z k + (-reflect x)) := by
  change reflectedProduct (shiftTest x a.test) (shiftTest y b.test) z =
    reflectedProduct a.test (shiftTest (y-reflect x) b.test) (fun k => z k + (-reflect x))
  rw [reflected_apply, reflected_apply]
  have h₁ : first a.size b.size (fun k => z k + (-reflect x)) =
      first a.size b.size z - fun _ => x := by
    funext i
    simp [first,sub_eq_add_neg]
  have h₂ : second a.size b.size (fun k => z k + (-reflect x)) - (fun _ => y-reflect x) =
      second a.size b.size z - fun _ => y := by
    funext i
    simp only [second,Pi.sub_apply,Function.comp_apply]
    abel
  rw [h₁]
  simp only [shiftTest,JointVacuum.translateTest_apply,h₂]

theorem combine (h : E1a S) (x y : Point) (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) :
    reflectedForm S (a.shift x hx) (b.shift y hy) =
      reflectedForm S a (b.shift (y-reflect x) (shifted_nonneg hx hy)) :=
  congrArg (parity a.labels * ·) (h (a.word b) (-reflect x) _ _ (a.pair_both b x y hx hy)).symm

theorem combine_time (h : E1a S) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    reflectedForm S (a.later s hs) (b.later t ht) =
      reflectedForm S a (b.later (s+t) (add_nonneg hs ht)) := by
  have e : time t - reflect (time s) = time (s+t) := by
    rw [reflect_time, sub_neg_eq_add, time_add, add_comm]
  unfold later
  rw [a.combine b h]
  congr 2

end Packet

def halfSpace := {x : Point | 0 ≤ x 0}

def translatedForm (S : Distributions r) (a b : Packet r) (x : Point) : ℂ :=
  if hx : 0 ≤ x 0 then reflectedForm S a (b.shift x hx) else 0

lemma translated_eq (S : Distributions r) (a b : Packet r) {x : Point} (hx : 0 ≤ x 0) :
    translatedForm S a b x = reflectedForm S a (b.shift x hx) := dite_eq_left hx

lemma translated_continuous (S : Distributions r) (a b : Packet r) :
    ContinuousOn (translatedForm S a b) halfSpace := by
  rw [continuousOn_iff_continuous_domRestrict]
  let p : halfSpace → ZeroTest (a.size + b.size) := fun x => a.pair (b.shift x.val x.property)
  have hp : Continuous p := by
    apply continuous_induced_rng.mpr
    have e : (fun x => (p x).val) =
        fun x : halfSpace => translateTest (backShift a.size b.size x.val) (a.pair b).val :=
      funext fun _ => a.pair_shift b _ _
    change Continuous (fun x => (p x).val)
    rw [e]
    exact (test_translate_continuous _).comp
      ((backShift_continuous _ _).comp continuous_subtype_val)
  exact (continuous_const.mul ((S (a.word b)).continuous.comp hp)).congr fun x =>
    (translated_eq S a b x.property).symm

theorem translated_growth (S : Distributions r) (a b : Packet r) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x ∈ halfSpace,
      ‖translatedForm S a b x‖ ≤ C * (1+‖backShift a.size b.size x‖)^d := by
  obtain ⟨C,d,hC,h⟩ := zeroTest_growth (S (a.word b)) (a.pair b).val
  refine ⟨C,d,hC,fun x hx => ?_⟩
  rw [translated_eq S a b hx, reflectedForm, norm_mul, parity_norm, one_mul]
  exact h _ _ (a.pair_shift b x hx)

end TensorOS
