module

public import TensorOS.ReversePoints
public import TensorOS.PointPackets

@[expose] public section

/-!
# Schwartz-weighted vectors for the reflected point kernel

The states are continuous on the support, with a continuous extension
by zero after weighting. No global Bochner norm estimate is needed.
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : WightmanAxioms B)
open scoped InnerProductSpace

theorem density (h : WightmanAxioms B) : OrderedDensity (construct h) (point h) :=
  ⟨fun i => (point_cont h i).mono (fun _ hx => chronological_injective hx),
    fun i f _ _ => construct_apply h i f⟩

def realization : WordVectors (point h) (Space h) :=
  ⟨state h,state_inner h⟩

def ket (i : Fin n → Index r) (x : Events n) : Space h := by
  classical
  exact if hx : x ∈ positiveTimes n then state h ⟨n,i,x,hx⟩ else 0

lemma ket_eq (i : Fin n → Index r) (hx : x ∈ positiveTimes n) :
    ket h i x = state h ⟨n,i,x,hx⟩ := by
  rw [ket,dite_eq_left hx]

lemma ket_gram (i : Fin n → Index r) {y : Events n} (hx : x ∈ positiveTimes n)
    (hy : y ∈ positiveTimes n) :
    ⟪ket h i x,ket h i y⟫_ℂ = parity i * point h (joined i i) (glue x y) :=
  (realization h).points i i hx hy

lemma ket_cont (i : Fin n → Index r) (hx : x ∈ positiveTimes n) :
    ContinuousAt (ket h i) x :=
  (realization h).point_cont (density h) i hx

def weighted (a : Packet r) (x : Events a.size) : Space h := a.test x • ket h a.labels x

lemma weighted_cont (a : Packet r) : Continuous (weighted h a) :=
  (realization h).weightedPoint_cont (density h) a

lemma weighted_inner (a b : Packet r) (x : Events a.size) (y : Events b.size) :
    ⟪weighted h a x,weighted h b y⟫_ℂ =
      parity a.labels * (point h (a.word b) (glue x y) * (a.pair b).val (glue x y)) :=
  (realization h).weightedPoint_inner a b x y

end Reverse

end TensorOS
