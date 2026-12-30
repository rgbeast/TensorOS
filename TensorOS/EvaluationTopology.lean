module

public import TensorOS.PacketGrid

@[expose] public section

/-!
# A countably based refinement of the topology of evaluation

An auxiliary bit records whether one functional maps an entire basic
neighborhood into a given disk neighborhood. Every point evaluation is
continuous in this refinement. No equicontinuity assumption is involved.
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
open TopologicalSpace
open scoped Classical
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
namespace Reduction

lemma zero_basis (n : ℕ) :
    ∃ V : Set (Set (ZeroTest n)), V.Countable ∧ IsTopologicalBasis V := by
  let := JointVacuum.second_countable n
  let : SecondCountableTopology (Test n) :=
    (transport n).toHomeomorph.isEmbedding.secondCountableTopology
  let : SecondCountableTopology (ZeroTest n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact ⟨countableBasis _,countable_countableBasis _,isBasis_countableBasis _⟩

def base (n : ℕ) := (zero_basis n).choose

instance (n : ℕ) : Countable (base n) := (zero_basis n).choose_spec.1.to_subtype

abbrev Bit (r : Tag → ℕ) :=
  Σ n, (Fin n → Index r) × (base n) × (countableBasis ℂ)

structure Hierarchy (r : Tag → ℕ) where
  S : Distributions r

def record (x : Hierarchy r) (c : Bit r) : ℕ :=
  if MapsTo (x.S c.2.1) c.2.2.1.val c.2.2.2.val then 1 else 0

instance : TopologicalSpace (Hierarchy r) :=
  TopologicalSpace.induced record inferInstance

instance [Countable Tag] : SecondCountableTopology (Hierarchy r) :=
  secondCountableTopology_induced _ _ record

theorem continuous_record (c : Bit r) : Continuous (fun x : Hierarchy r => record x c) :=
  (continuous_apply c).comp (show Continuous (record (r := r)) from continuous_induced_dom)

theorem continuous_eval (i : Fin n → Index r) (f : ZeroTest n) :
    Continuous (fun x : Hierarchy r => x.S i f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_def.mpr fun V hV => ?_
  obtain ⟨v,hv,hfv,hvV⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp hV
  have hu : (x.S i) ⁻¹' v ∈ 𝓝 f :=
    (x.S i).continuous.continuousAt (((isBasis_countableBasis ℂ).isOpen hv).mem_nhds hfv)
  obtain ⟨u,hu,hfu,hm⟩ := (zero_basis n).choose_spec.2.mem_nhds_iff.mp hu
  let c : Bit r := ⟨n,i,⟨u,hu⟩,⟨v,hv⟩⟩
  have hx : record x c = 1 := ite_eq_left (show MapsTo (x.S i) u v from hm)
  have ho : {(1:ℕ)} ∈ 𝓝 (record x c) := (isOpen_discrete _).mem_nhds hx
  filter_upwards [(continuous_record c).continuousAt (x := x) ho] with y hy
  have he : MapsTo (y.S i) u v := by
    by_contra hh
    change record y c = 1 at hy
    simp [record,c,hh] at hy
  exact hvV (he hfu)

end Reduction

end TensorOS
