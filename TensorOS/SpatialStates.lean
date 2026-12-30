module

public import TensorOS.PointPackets

@[expose] public section

/-!
# Compact packet integrals in the initial reflection Hilbert space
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
namespace E2
open MeasureTheory
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ} {S : Distributions r} {A : Schwinger r}
    {x : Events n} {y : Events m} (e : E2 S)

def realization (h : OrderedDensity S A) : WordVectors A e.Space :=
  ⟨e.state,e.point_inner h⟩

def point (i : Fin n → Index r) (x : Events n) : e.Space := by
  classical
  exact if hx : x ∈ positiveTimes n then e.state ⟨n,i,x,hx⟩ else 0

lemma point_eq (i : Fin n → Index r) (hx : x ∈ positiveTimes n) :
    e.point i x = e.state ⟨n,i,x,hx⟩ := by
  unfold point
  rw [dite_eq_left hx]

lemma points (h : OrderedDensity S A) (i : Fin n → Index r) (j : Fin m → Index r)
    (hx : x ∈ positiveTimes n) (hy : y ∈ positiveTimes m) :
    ⟪e.point i x,e.point j y⟫_ℂ = parity i * A (joined i j) (glue x y) :=
  (e.realization h).points i j hx hy

lemma point_cont (h : OrderedDensity S A) (i : Fin n → Index r) (hx : x ∈ positiveTimes n) :
    ContinuousAt (e.point i) x :=
  (e.realization h).point_cont h i hx

def weightedPoint (a : Packet r) (x : Events a.size) := a.test x • e.point a.labels x

def smeared (a : Packet r) := ∫ x, e.weightedPoint a x

lemma weightedPoint_cont (h : OrderedDensity S A) (a : Packet r) : Continuous (e.weightedPoint a) :=
  (e.realization h).weightedPoint_cont h a

lemma weightedPoint_integrable (h : OrderedDensity S A) {a : Packet r} (ha : HasCompactSupport ⇑a.test) :
    Integrable (e.weightedPoint a) :=
  (e.realization h).weightedPoint_integrable h (a := a) ha

lemma weightedPoint_inner (h : OrderedDensity S A) (a b : Packet r) (x : Events a.size)
    (y : Events b.size) :
    ⟪e.weightedPoint a x,e.weightedPoint b y⟫_ℂ =
      parity a.labels * (A (a.word b) (glue x y) * (a.pair b).val (glue x y)) :=
  (e.realization h).weightedPoint_inner a b x y

end E2

end TensorOS
