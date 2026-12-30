module

public import TensorOS.PointPackets
public import TensorOS.SlabPositivity

@[expose] public section

/-!
# Equivalence of point and packet reflection positivity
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


namespace TensorOS.OrderedDensity

open CompactOS MeasureTheory
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}

/-- Only the ordered density is needed. In particular no rotation,
translation, growth or cluster hypothesis enters this equivalence. -/
theorem positive_iff (h : OrderedDensity S A) : E2 S ↔ MatrixPositive (pointForm A) := by
  refine ⟨fun e => e.point_positive h,fun hp => CompactOS.positive_iff.mp ?_⟩
  let U : EuclideanStates.ReflectionData (Word r) := ⟨pointForm A,hp⟩
  let w : WordVectors A U.Hilbert := ⟨U.vector,U.inner⟩
  have hc (a : Chain r) : HasCompactSupport ⇑a.packet.test :=
    product_compact a.slab.f a.slab.compact
  intro α s i c
  exact matrix_of_vectors (fun a : Chain r => w.smeared a.packet)
    (fun a b => w.smeared_inner h (a := a.packet) (b := b.packet) (hc a) (hc b)) s i c

theorem slab_iff (h : OrderedDensity S A) :
    CompactOS.Positive (restrict S) ↔ MatrixPositive (pointForm A) :=
  CompactOS.positive_iff.trans h.positive_iff

end TensorOS.OrderedDensity
