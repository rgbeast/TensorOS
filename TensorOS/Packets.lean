module

public import TensorOS.ReflectionGeometry

@[expose] public section

/-!
# Smeared reflection positivity for finite-rank tensor fields

A packet consists of one time-ordered word of component labels together
with an arbitrary joint Schwartz test supported at positive increasing
times. The Gram matrix ranges over packets of different arities.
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
open JointVacuum (translateTest changeVariables onEach)
open Wightman.Multiplet (multiplier)
open Lists (Cut)
open Reconstruction (MatrixPositive)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {m : ℕ}

def signIndex (j : Fin 4) : ℂ := if j = 0 then -1 else 1

def parity (i : Fin n → Index r) : ℂ := ∏ k, ∏ l, signIndex ((i k).2 l)

lemma parity_conj (i : Fin n → Index r) : conj (parity i) = parity i := by
  simp [parity,signIndex,apply_ite (conj : ℂ → ℂ)]

lemma parity_sq (i : Fin n → Index r) : parity i * parity i = 1 := by
  have he (j : Fin 4) : signIndex j * signIndex j = 1 := by
    by_cases hj : j = 0 <;> simp [signIndex, hj]
  simp only [parity, ← Finset.prod_mul_distrib, he, Finset.prod_const_one]

lemma parity_norm (i : Fin n → Index r) : ‖parity i‖ = 1 := by
  have he (j : Fin 4) : ‖signIndex j‖ = 1 := by
    by_cases hj : j = 0 <;> simp [signIndex,hj]
  simp only [parity, norm_prod, he, Finset.prod_const_one]

lemma sign_multiplier (j : Fin 4) : signIndex j * multiplier j = conj (multiplier j) := by
  by_cases h : j = 0 <;> simp [signIndex,multiplier,h]

lemma parity_factors (i : Fin n → Index r) : parity i * factors i = conj (factors i) := by
  simp only [parity, factors, Wightman.Multiplet.phase, ← Finset.prod_mul_distrib,
    sign_multiplier, map_prod]

def joined {X : Type} (i : Fin n → X) (j : Fin m → X) := (Cut.atLength n m).join i j

lemma factors_joined (i : Fin n → Index r) (j : Fin m → Index r) :
    factors (joined i j) = factors i * factors j := by
  change (∏ k, (Wightman.Multiplet.phase ∘ (Cut.atLength n m).join i j) k) = _
  rw [Lists.Cut.join_map,Lists.Cut.prod_join]
  rfl

lemma reflection_factors (i : Fin n → Index r) (j : Fin m → Index r) :
    parity i * factors (joined i j) = ComponentData.reflectionPhase i j := by
  rw [factors_joined, ← mul_assoc, parity_factors, factors, map_prod]
  rfl

def reflectedProduct (f : Test n) (g : Test m) : Test (n+m) :=
  conjTensorProduct (changeVariables (onEach reflect n) f) g

lemma reflected_apply (f : Test n) (g : Test m) (z : Events (n+m)) :
    reflectedProduct f g z = conj (f (first n m z)) * g (second n m z) := by
  rw [reflectedProduct, conj_tensor_apply]
  rfl

theorem reflected_support {f : Test n} {g : Test m}
    {z : Events (n+m)} (hz : z ∈ tsupport ⇑(reflectedProduct f g)) :
    first n m z ∈ tsupport ⇑f ∧ second n m z ∈ tsupport ⇑g := by
  rw [show ⇑(reflectedProduct f g) = fun y => conj (f (first n m y)) * g (second n m y)
    from funext (reflected_apply f g)] at hz
  exact ⟨tsupport_comp_subset_preimage f (first_cont n m)
    (tsupport_comp_subset (g := conj) (map_zero _) (f ∘ first n m) (tsupport_mul_subset_left hz)),
    tsupport_comp_subset_preimage g (second_cont n m) (tsupport_mul_subset_right hz)⟩

structure Packet (r : Tag → ℕ) where
  size : ℕ
  labels : Fin size → Index r
  test : Test size
  support : tsupport ⇑test ⊆ positiveTimes size

namespace Packet
variable (a b : Packet r)

def word := joined a.labels b.labels

lemma ordered : tsupport ⇑(reflectedProduct a.test b.test) ⊆ chronological (a.size+b.size) := by
  intro z hz
  have h := reflected_support hz
  simpa only [glue_first_second] using glue_ordered (a.support h.1) (b.support h.2)

def pair : ZeroTest (a.size+b.size) :=
  ⟨reflectedProduct a.test b.test, flat_off fun _ hx => chronological_injective (a.ordered b hx)⟩

def shift (x : Point) (h : 0 ≤ x 0) : Packet r :=
  ⟨a.size,a.labels,shiftTest x a.test,shift_support h a.support⟩

def later (s : ℝ) (hs : 0 ≤ s) := a.shift (time s) (time_time s ▸ hs)

lemma later_zero : a.later 0 le_rfl = a := by
  have ht : shiftTest (time 0) a.test = a.test := by
    apply SchwartzMap.ext
    intro x
    change a.test (x - fun _ => time 0) = a.test x
    rw [time_zero]
    exact congrArg a.test (sub_zero x)
  simp only [later,shift]
  congr

lemma later_test (s : ℝ) (hs : 0 ≤ s) (x : Events a.size) :
    (a.later s hs).test x = a.test (x - fun _ => time s) := rfl

end Packet

def reflectedForm (S : Distributions r) (a b : Packet r) :=
  parity a.labels * S (a.word b) (a.pair b)

/-- Reflection positivity in its joint Hermitian matrix form. -/
def E2 (S : Distributions r) := MatrixPositive (reflectedForm S)

end TensorOS
