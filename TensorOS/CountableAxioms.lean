module

public import TensorOS.EuclideanQuestions

@[expose] public section

/-!
# A countable subfamily of the actual Euclidean axioms

For countably many tensor species the same selection works for all
continuous hierarchies, before imposing any arity or tempering budget.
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
open Reconstruction (checkProbe matrix_countable Nonnegative nonnegative_closed finiteValue)
open scoped Classical
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r}
namespace Reduction
variable [Countable Tag]

theorem selection (r : Tag → ℕ) :
    ∃ D : Set (Question r), D.Countable ∧ ∀ S : Distributions r, (∀ c ∈ D, pass S c) ↔ Basic S := by
  let bad := fun c : Question r => {x : Hierarchy r | pass x.S c}ᶜ
  obtain ⟨D,hD,he⟩ := TopologicalSpace.isOpen_iUnion_countable bad (fun c => (closed_pass c).isOpen_compl)
  refine ⟨D,hD,fun S => ⟨fun h => pass_iff.mp ?_,fun h c _ => pass_iff.mpr h c⟩⟩
  intro c
  by_contra hf
  have hx : (⟨S⟩ : Hierarchy r) ∈ ⋃ i, bad i := mem_iUnion.mpr ⟨c,hf⟩
  rw [← he] at hx
  obtain ⟨i,hi,hb⟩ := mem_iUnion₂.mp hx
  exact hb (h i hi)

def checks (r : Tag → ℕ) := (selection r).choose

theorem countable (r : Tag → ℕ) : (checks r).Countable := (selection r).choose_spec.1

theorem checks_iff : (∀ c ∈ checks r, pass S c) ↔ Basic S := (selection r).choose_spec.2 S

theorem reconstruction (s : ℝ) (hs : 0 < s) :
    ((∀ c ∈ checks r, pass S c) ∧ SampleBound S ∧ TimeSmall S s) ↔
      ∃! B : ComponentData.Kernels r, FullBoundary S B ∧ ComponentData.WightmanAxioms B := by
  rw [checks_iff,cluster_correspondence hs]

theorem gapped {s μ : ℝ} (hs : 0 < s) (hm : 0 < μ) :
    ((∀ c ∈ checks r, pass S c) ∧ SampleBound S ∧ GridGap S s μ) ↔
      ∃! B : ComponentData.Kernels r, FullBoundary S B ∧
        ∃ w : ComponentData.WightmanAxioms B, EnergyGap w μ := by
  rw [checks_iff,gap_correspondence hs hm]

end Reduction

end TensorOS
