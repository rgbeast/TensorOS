module

public import TensorOS.ReverseSymmetry
public import TensorWightman.TruncatedLimits
public import TensorWightman.SpatialCluster

@[expose] public section

/-!
# The reflected point kernel is a genuine Gram kernel

Use arbitrary positive configurations and the mixed packet form.
All polarizations and all arities live in a single positive matrix.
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
open Reconstruction (MatrixPositive)
open scoped InnerProductSpace

def laplacePacket (a : Word r) : TestPacket r :=
  ⟨a.size,a.labels,laplaceTest (Multi.delta _ (Forward.asFour _ a.config))⟩

theorem laplace_mean (a : Word r) :
    point h a.labels a.config = factors a.labels * B a.labels (laplacePacket a).test := by
  have hr : AnalyticData.Represents (AnalyticData.canonical B) B :=
    AnalyticData.canonical_represents h.spectrum
  rw [point_positive h hr _ a.positive,euclideanTrace,wick_asFour]
  exact congrArg (factors a.labels * ·) (hr.wick_value _ (positiveTimes_iff.mp a.positive))

theorem gram_entry (a b : Word r) :
    pointForm (point h) a b = conj (factors a.labels) * factors b.labels *
      mixed B (laplacePacket a) (laplacePacket b) := by
  let C := Lists.Cut.atLength a.size b.size
  let j := C.join a.labels b.labels
  have hx := positiveTimes_iff.mp a.positive
  have hy := positiveTimes_iff.mp b.positive
  have hr : AnalyticData.Represents (AnalyticData.canonical B) B :=
    AnalyticData.canonical_represents h.spectrum
  have ha := h.kinematics.invariant j
  have ht := h.tails j
  have he := (Forward.reflected_value ha ht C hx hy).trans (ha.fuse ht C hx hy).symm
  rw [pointForm,ordered h hr _ (glue_ordered a.positive b.positive)]
  change pointForm (euclideanTrace (AnalyticData.canonical B)) a b = _
  rw [trace_form]
  have hp : reflectionPhase a.labels b.labels = conj (factors a.labels) * factors b.labels :=
    by simp only [factors,map_prod,reflectionPhase]
  rw [hp]
  exact congrArg (_ * ·) he

theorem point_positive_matrix (h : WightmanAxioms B) : MatrixPositive (pointForm (point h)) := by
  have hm : MatrixPositive (mixed B) := by
    rw [show mixed B = fun a b => ComponentData.ordered B (packetStar a) b from
      funext fun a => funext fun b => mixed_ordered B a b]
    exact h.positivity
  have hv : MatrixPositive (fun a b : Word r => mixed B (laplacePacket a) (laplacePacket b)) :=
    fun s a c => hm s (laplacePacket ∘ a) c
  intro α s a c
  exact hv.weight (fun a => factors a.labels) (gram_entry h) s a c

def stateSpace (h : WightmanAxioms B) : EuclideanStates.ReflectionData (Word r) :=
  ⟨pointForm (point h),point_positive_matrix h⟩

abbrev Space (h : WightmanAxioms B) := (stateSpace h).Hilbert

def state (a : Word r) : Space h := (stateSpace h).vector a

lemma state_inner (a b : Word r) :
    ⟪state h a,state h b⟫_ℂ = pointForm (point h) a b :=
  (stateSpace h).inner _ _

end Reverse

end TensorOS
