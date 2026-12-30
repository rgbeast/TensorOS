module

public import TensorOS.CartesianGram
public import TensorOS.FiniteLabelBounds

@[expose] public section

/-!
# A single real decoder recovers every word and both growth conditions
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


namespace TensorOS.Cartesian

open MeasureTheory
variable {n m : ℕ}

namespace Family
variable {I : Type} (A : Family I)

open CompactOS

def count (a : A.Label) := (A.resolution a).choose

def tensor (a : A.Label) : Fin (A.count a) → DegreePair :=
  (A.resolution a).choose_spec.choose

def factor (a : A.Label) : Fin (A.count a) → ℝ :=
  (A.resolution a).choose_spec.choose_spec.choose

def back : Shell.Mixing A.Label (Index A.rank) where
  terms a := Fin (A.count a)
  atom a l := A.expand a (A.tensor a l)
  weight a l := A.factor a l

variable {V : Type} [AddCommMonoid V] [Module ℂ V]

abbrev Options (a : Fin n → A.Label) := (k : Fin n) → Fin (A.count (a k))

def tensorWord (a : Fin n → A.Label) (u : A.Options a) :=
  fun k => A.expand (a k) (A.tensor (a k) (u k))

def scalar (a : Fin n → A.Label) (u : A.Options a) := ∏ k, A.factor (a k) (u k)

def decode (F : (Fin n → Index A.rank) → V) (a : Fin n → A.Label) :=
  ∑ u : A.Options a, (A.scalar a u : ℂ) • F (A.tensorWord a u)

theorem decode_combine (F : (Fin n → A.Label) → V) (a : Fin n → A.Label) :
    A.decode (A.combine F) a = F a :=
  A.resolve_with a (fun k => A.count (a k)) (fun k => A.tensor (a k))
    (fun k => A.factor (a k)) (fun k => (A.resolution (a k)).choose_spec.choose_spec.choose_spec)
    V F

theorem readback (X : Shell.Forms A.Label) : A.back.apply (fun _ => A.lift X) = X := by
  funext n a
  have hs := A.decode_combine (X n) a
  simp only [decode,scalar,Complex.ofReal_prod] at hs
  exact hs

theorem channels_iff (X : Shell.Forms A.Label) :
    Shell.Channels (fun _ => A.lift X) ↔ Shell.Channels X := by
  refine ⟨fun h => ?_,fun h => h.mix A.mixing⟩
  simpa only [A.readback] using h.mix A.back

theorem growth_iff (X : Shell.Forms A.Label) :
    Growth (A.lift X) ↔ Shell.Uniform X := by
  rw [← Shell.uniform_iff]
  refine ⟨fun h => ?_,fun h => h.mix A.mixing⟩
  simpa only [A.readback] using h.mix A.back

end Family

end TensorOS.Cartesian
