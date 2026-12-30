module

public import TensorOS.PacketContinuity
public import TensorWightman.CountableSchwartz

@[expose] public section

/-!
# A fixed countable dense family of compact positive-time tests

The choice is made in the test space, separately for each word length.
It is independent of all correlation functions and all time spacings.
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
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}

namespace PacketGrid
open TopologicalSpace

abbrev Compact (n : ℕ) := {f : SupportedTest n // HasCompactSupport ⇑f.val}

theorem exists_family (n : ℕ) :
    ∃ D : Set (SupportedTest n), D.Countable ∧ Dense D ∧ ∀ f ∈ D, HasCompactSupport ⇑f.val := by
  let := JointVacuum.second_countable n
  let : SecondCountableTopology (Test n) :=
    (transport n).toHomeomorph.isEmbedding.secondCountableTopology
  let : SecondCountableTopology (SupportedTest n) := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (Compact n) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C,hC,hD⟩ := exists_countable_dense (Compact n)
  refine ⟨Subtype.val '' C,hC.image _,?_,?_⟩
  · intro f
    let cut (t : ℝ) := f.val - Carriers.tail f.val t
    have H (t : ℝ) : tsupport ⇑(cut t) ⊆ positiveTimes n :=
      (tsupport_sub _ _).trans (union_subset f.property
        ((tsupport_smul_subset_right _ (⇑f.val)).trans f.property))
    let g (t : ℝ) : Compact n := ⟨⟨cut t,H t⟩,Carriers.compact f.val t⟩
    have ht : Tendsto (fun t => (g t).val) atTop (𝓝 f) := by
      rw [tendsto_subtype_rng]
      simpa only [sub_zero] using!
        (tendsto_const_nhds (x := f.val)).sub (Carriers.tail_small f.val)
    apply isClosed_closure.mem_of_tendsto ht
    filter_upwards with t
    exact mem_closure_image continuous_subtype_val.continuousAt (hD (g t))
  · rintro _ ⟨f,_,rfl⟩
    exact f.property

def family (n : ℕ) := (exists_family n).choose

theorem countable (n : ℕ) : (family n).Countable := (exists_family n).choose_spec.1

theorem dense (n : ℕ) : Dense (family n) := (exists_family n).choose_spec.2.1

theorem compact {f : SupportedTest n} (hf : f ∈ family n) : HasCompactSupport ⇑f.val :=
  (exists_family n).choose_spec.2.2 f hf

def selected (a : Packet r) : Prop :=
  (⟨a.test,a.support⟩ : SupportedTest a.size) ∈ family a.size

lemma all_packets {P : Packet r → Prop}
    (hp : ∀ a, selected a → P a)
    (hc : ∀ {n : ℕ} (i : Fin n → Index r), IsClosed {f : SupportedTest n | P (packetOf i f)}) :
    ∀ a, P a := by
  intro a
  have hh : family a.size ⊆ {f | P (packetOf a.labels f)} :=
    fun f hf => hp (packetOf a.labels f) hf
  exact closure_minimal hh (hc _) (dense a.size ⟨a.test,a.support⟩)

theorem total (e : E2 S) :
    Last.Total (fun a : {a : Packet r // selected a} => e.vector a.val) := by
  apply Reeh.total_of_inner
  intro u hu
  apply e.reflectionSpace.total.test
  intro a
  have hc : ⟪u,e.vector a⟫_ℂ = 0 :=
    all_packets (P := fun b => ⟪u,e.vector b⟫_ℂ = 0)
      (fun b hb => hu ⟨b,hb⟩)
      (fun i => isClosed_eq (continuous_const.inner (e.vector_cont i)) continuous_const) a
  change ⟪e.vector a,u⟫_ℂ = 0
  rw [← inner_conj_symm,hc,map_zero]

end PacketGrid

end TensorOS
