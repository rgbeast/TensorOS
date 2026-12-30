module

public import TensorOS.SlabDensity
public import TensorOS.SlabForm
public import TensorWightman.TruncatedLimits

@[expose] public section

/-!
# Real slab products suffice for the full reflected form

The two sides of a reflected product may have different lengths
and unrelated tensor labels. We first realize the span and then use
continuity in arbitrary joint test packets.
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

namespace TensorOS.CompactOS
open MeasureTheory Separated Metric
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

open scoped InnerProductSpace
variable {X : Distributions r}

namespace Positive
variable (h : Positive (restrict X))

def reflection : EuclideanStates.ReflectionData (Chain r) :=
  ⟨gram (restrict X),h⟩

abbrev Hilbert := h.reflection.Hilbert

def left (i : Fin n → Index r) (f : Test n) (v : h.Hilbert) :=
  ∀ a : Chain r, ⟪v,h.reflection.vector a⟫_ℂ = ambient X i a.labels f a.slab.test

def realization (i : Fin n → Index r) (f : Test n) (v : h.Hilbert) :=
  h.left i f v ∧ ∀ {m : ℕ} (j : Fin m → Index r) (g : Test m) (w : h.Hilbert),
    h.left j g w → ⟪w,v⟫_ℂ = ambient X j i g f

theorem realize (i : Fin n → Index r) {f : Test n} (hf : f ∈ span n) :
    ∃ v, h.realization i f v := by
  unfold span at hf
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨p,rfl⟩ := hu
    let a : Chain r := ⟨n,i,p⟩
    refine ⟨h.reflection.vector a,fun b => ?_,fun j g w hw => hw a⟩
    exact (h.reflection.inner a b).trans (ambient_packet X a.packet b.packet).symm
  | zero =>
    exact ⟨0,fun a => by rw [inner_zero_left,ambient_zero_left],
      fun j g w _ => by rw [inner_zero_right,ambient_zero_right]⟩
  | add f g _ _ hf hg =>
    obtain ⟨v,lv,rv⟩ := hf
    obtain ⟨u,lu,ru⟩ := hg
    refine ⟨v+u,fun a => ?_,fun j p w hw => ?_⟩
    · rw [inner_add_left,lv a,lu a,ambient_add_left]
    rw [inner_add_right,rv j p w hw,ru j p w hw,ambient_add_right]
  | smul c f _ hf =>
    obtain ⟨v,lv,rv⟩ := hf
    refine ⟨c • v,fun a => ?_,fun j g w hw => ?_⟩
    · rw [inner_smul_left,lv a,ambient_smul_left]
    rw [inner_smul_right,rv j g w hw,ambient_smul_right]

theorem joint (h : Positive (restrict X)) : E2 X := by
  choose u hu ht using (fun a : Packet r => approximate a)
  choose v hv using (fun k (a : Packet r) => h.realize a.labels (hu a k))
  intro α s p c
  refine MatrixPositive.limit (B := fun k a b => ⟪v k a,v k b⟫_ℂ) (L := atTop) ?_ ?_ s p c
  · exact Eventually.of_forall fun k => matrix_of_vectors (v k) fun _ _ => rfl
  intro a b
  have hh := ((ambient_continuous X a.labels b.labels).tendsto (a.test,b.test)).comp
    ((ht a).prodMk_nhds (ht b))
  rw [← ambient_packet]
  exact hh.congr fun k => ((hv k b).2 _ _ _ (hv k a).1).symm

end Positive

theorem positive_iff : Positive (restrict X) ↔ E2 X := ⟨Positive.joint,positive_of_joint⟩

end TensorOS.CompactOS
