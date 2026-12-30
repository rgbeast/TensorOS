module

public import TensorOS.LaplaceDensity
public import TensorWightman.CountableSchwartz

@[expose] public section

/-!
# Universal ordered test sequences for individual Wightman evaluations

The dictionary is fixed separately for each arity. The choice of the
subsequence uses the requested Minkowski test alone. Neither choice uses
tensor labels, a growth budget, a measure, or any field theory.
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
open MeasureTheory
open JointVacuum (JointTest relative TailSupport ShiftInvariant toRelative relative_read)
open Forward (carrier complexPhase phase_interior)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {S : Distributions r}
open TopologicalSpace
namespace Laplace
namespace Determining
variable (V : Determining n)

theorem sequence_exists :
    ∃ d : ℕ → graph V.space, DenseRange d ∧ DenseRange (fun j => (d j).val.2) := by
  let := JointVacuum.momentum_second_countable n
  let := JointVacuum.second_countable n
  let : SecondCountableTopology (Test n) :=
    (transport n).toHomeomorph.isEmbedding.secondCountableTopology
  let : SecondCountableTopology (ZeroTest n) := Subtype.secondCountableTopology _
  let : SecondCountableTopology (graph V.space) := Subtype.secondCountableTopology _
  let d := denseSeq (graph V.space)
  let q : graph V.space → RawTest n := fun x => x.val.2
  have hd : DenseRange q := by
    apply V.dense.mono
    rintro p ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  exact ⟨d,denseRange_denseSeq _,hd.comp (denseRange_denseSeq _) continuous_subtype_val.snd⟩

def sequence := V.sequence_exists.choose

def probe (j : ℕ) : ZeroTest n := (V.sequence j).val.1

def momentum (j : ℕ) : RawTest n := (V.sequence j).val.2

theorem probe_spec (j : ℕ) : Represents (V.probe j) (V.momentum j) :=
  (V.sequence j).property.1

theorem probe_mem (j : ℕ) : V.probe j ∈ V.space := (V.sequence j).property.2

theorem indices_exist (F : JointTest n) :
    ∃ a : ℕ → ℕ, Tendsto (fun k => V.momentum (a k)) atTop (𝓝 (toRelative F)) := by
  let := JointVacuum.momentum_second_countable n
  have hd : DenseRange (fun j => V.momentum j) := V.sequence_exists.choose_spec.2
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (hd (toRelative F))
  choose a ha using hg
  exact ⟨a,ht.congr fun k => (ha k).symm⟩

def indices (F : JointTest n) := (V.indices_exist F).choose

def inverseTest (F : JointTest n) (k : ℕ) := V.probe (V.indices F k)

end Determining

def standard (n : ℕ) := (Window.whole n).system

def probe (n j : ℕ) := (standard n).probe j

def inverseTest (F : JointTest n) (k : ℕ) := probe n ((standard n).indices F k)

theorem compact (F : JointTest n) (k : ℕ) :
    HasCompactSupport ⇑(inverseTest F k).val :=
  ((standard n).probe_spec _).compact

theorem ordered (F : JointTest n) (k : ℕ) :
    tsupport ⇑(inverseTest F k).val ⊆ chronological n :=
  ((standard n).probe_spec _).ordered

end Laplace

theorem Boundary.inversion_on (b : Boundary S B) (V : Laplace.Determining n) (i : Fin n → Index r)
    (hs : ShiftInvariant (B i)) (F : JointTest n) :
    Tendsto (fun k => (factors i)⁻¹ * S i (V.inverseTest F k)) atTop (𝓝 (B i F)) := by
  have h := ((relative (B i)).continuous.tendsto _).comp (V.indices_exist F).choose_spec
  rw [relative_read] at h
  apply h.congr'
  filter_upwards with k
  rw [Laplace.Determining.inverseTest,b.laplace_pair i hs (V.probe_spec _),
    inv_mul_cancel_left₀ (factors_ne i)]
  rfl

theorem Boundary.inversion (b : Boundary S B) (i : Fin n → Index r)
    (hs : ShiftInvariant (B i)) (F : JointTest n) :
    Tendsto (fun k => (factors i)⁻¹ * S i (Laplace.inverseTest F k)) atTop (𝓝 (B i F)) :=
  b.inversion_on (Laplace.standard n) i hs F

end TensorOS
