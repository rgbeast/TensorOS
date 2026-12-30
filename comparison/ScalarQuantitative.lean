module

public import ScalarTheorem
public import TensorOS.OriginalGrowth

@[expose] public section

/-!
# The exact OS II scalar comparator

Only scalar data, without importing a scalar OS reconstruction proof,
are used in this specialization.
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

namespace TensorOS.ScalarCheck
open OSReconstructionAudit (OS arityLinearGrowth)
open Scalar (rank label)
variable {n m : ℕ} {I : Type} (A : OS 3)

open TensorWightman.OS.ScalarBridge
open OSReconstructionAudit (originalGrowth wickPair)

theorem original_eq (r : ℕ) (f : Test n) :
    Coordinates.original n r f = OSReconstructionAudit.originalSeminorm 3 n r f := rfl

theorem input_original (g : originalGrowth A) : OriginalGrowth (scalar A) :=
  fun _ _ => ⟨g.sobolev_index,g.alpha,g.gamma,g.sobolev_index_pos,g.alpha_pos,
    fun hn _ _ => g.growth_estimate _ hn⟩

theorem output_original (Z : OSReconstructionAudit.Wightman 3)
    (h : OutputGrowth (hierarchy Z)) : OSReconstructionAudit.outputGrowth 3 Z.W := by
  obtain ⟨w,C,D,hw,hc,hd,hb⟩ := h univ (finite_univ)
  refine ⟨w,C,D,hw,hc,hd,?_⟩
  intro n hn f
  have he : hierarchy Z (fun _ : Fin n => label) (transport n f) = Z.W n f :=
    read (packed Z) f
  rw [← he]
  exact hb hn _ (fun _ => mem_univ _) f

theorem scalar_os_ii (g : originalGrowth A) :
    ∃ Z : OSReconstructionAudit.Wightman 3, wickPair A.S Z.W ∧
      OSReconstructionAudit.outputGrowth 3 Z.W ∧ IntegrablePair A.S Z.W ∧
      ∀ V : OSReconstructionAudit.Family 3, wickPair A.S V → V = Z.W := by
  have e : Euclidean (scalar A) :=
    ⟨⟨fun _ => g.normalized_zero,invariance A,reflection A,cluster A⟩,symmetry A⟩
  obtain ⟨B,⟨hb,hw,hg⟩,_⟩ := tensor_os_original e (input_original A g)
  obtain ⟨Z,hZ⟩ := (exact_range B).mp hw
  have hp := output A Z (hZ.symm ▸ hb)
  exact ⟨Z,hp,output_original Z (hZ.symm ▸ hg),(integrable_pair_iff Z A.E0_linear).mp hp,
    fun _ hv => wick_unique_of_pair hv hp⟩

theorem scalar_comparator_os_ii : OSReconstructionAudit.EToROSII 3 := by
  intro A h
  obtain ⟨Z,hp,hg,_,hu⟩ := scalar_os_ii A h
  exact ⟨Z,hp,hg,hu⟩

#print axioms scalar_os_ii
#print axioms scalar_comparator_os_ii

end TensorOS.ScalarCheck
