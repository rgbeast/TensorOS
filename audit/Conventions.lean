module

import TensorOS

/-!
Independent consumer checks. The equalities on the right are hand-derived
examples in the conventions of the proposed paper. No example supplies
an assumption to the library.
-/

noncomputable section
open Matrix
open scoped Real
open TensorWightman TensorWightman.QFT TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.ComponentData (Indices)
open Wightman.Multiplet (multiplier phase)
open Complex (I)
open TensorOS

namespace Consumer

abbrev rank (s : ℕ) := s
def scalar : Index rank := ⟨0, Fin.elim0⟩
def vector (a : Fin 4) : Index rank := ⟨1, fun _ => a⟩
def tt : Index rank := ⟨2, fun _ => 0⟩
def mixed (a : Fin 4) : Fin 2 → Index rank := ![scalar, vector a]
def single (a : Index rank) : Fin 1 → Index rank := fun _ => a

example : parity (single (vector 0)) = -1 ∧ factors (single (vector 0)) = I := by
  simp [single, vector, parity, signIndex, factors, Wightman.Multiplet.phase, multiplier, rank]
  change (-1 : ℂ)^1 = -1 ∧ I^1 = I
  simp

example : parity (single tt) = 1 ∧ factors (single tt) = -1 := by
  simp [single, tt, parity, signIndex, factors, Wightman.Multiplet.phase, multiplier, rank]
  change (-1 : ℂ)^2 = 1 ∧ I^2 = -1
  simp

example : parity (mixed 0) * factors (joined (mixed 0) (single (vector 1))) = -I := by
  rw [factors_joined]
  simp [mixed, single, scalar, vector, parity, signIndex, factors, Wightman.Multiplet.phase, multiplier,
    rank, Fin.prod_univ_two]
  change (∏ l : Fin 0, signIndex l.elim0) * (-1)^1 *
    ((∏ l : Fin 0, multiplier l.elim0) * I^1) = -I
  simp

example (a b c : ℕ) : joined ![a,b] ![c] = ![b,a,c] := by
  funext j
  fin_cases j <;> rfl

example (s t u : ℝ) :
    glue ![time s, time t] ![time u] = ![time (-t),time (-s),time u] := by
  funext j k
  fin_cases j <;> fin_cases k <;> rfl

example (U : Mat) (a b : Fin 4) :
    tensorEntry (liftMat U) (mixed a) (fun _ _ => b) = (U b a : ℂ) := by
  simp [tensorEntry, mixed, scalar, vector, rank, Fin.prod_univ_two]
  change (∏ l : Fin 0, (U b l.elim0 : ℂ)) * (U b a : ℂ)^1 = (U b a : ℂ)
  simp

def quarter := Planes.turn 0 (π/2)

lemma q01 : quarter 0 1 = 1 := by
  simpa [quarter] using Planes.first 0 (π/2) (Pi.single 1 (1 : ℝ))

lemma q10 : quarter 1 0 = -1 := by
  simpa [quarter] using Planes.second 0 (π/2) (Pi.single 0 (1 : ℝ))

example : complexMatrix quarter 0 1 = I ∧ complexMatrix quarter 1 0 = I := by
  simp [complexMatrix, multiplier, q01, q10, Complex.inv_I]

example (p : H4) : front p 0 = p 3 ∧ front p 1 = p 0 := by
  exact ⟨rfl, rfl⟩

example (t x E P : ℝ) :
    Cone.exponent 2 ![0, (t, x, 0, 0)] ![0, (E, P, 0, 0)] =
      -((E : ℂ) * t) + I * P * x := by
  apply Complex.ext <;>
    simp [Cone.exponent, Cone.temporal, Cone.positional, Fin.sum_univ_two, Pairing.dot] <;>
    ring

end Consumer
