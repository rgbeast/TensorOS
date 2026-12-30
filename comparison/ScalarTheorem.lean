module

public import ScalarSequences
public import OSBoundary

@[expose] public section

/-!
# An independent proof of the upstream qualitative E-to-R statement at d = 3

Only the specification and the scalar data conversions are used. The
existence proof here instantiates the mixed tensor reconstruction theorem.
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
open OSReconstructionAudit (wickPair)

theorem output (Z : OSReconstructionAudit.Wightman 3)
    (h : FullBoundary (scalar A) (hierarchy Z)) : wickPair A.S Z.W := by
  obtain ⟨F,hp,hr⟩ := h
  apply pair_iff.mpr
  intro n
  let i : Fin n → Index rank := fun _ => label
  have hw := witness_of_extension (W := packed Z)
    ((hr i).extension.restrict (subset_univ _))
  refine ⟨F i,⟨hw.1,?_⟩,?_⟩
  · intro f y hy
    simpa only [ray_point] using! hw.2.2 f y hy
  · intro f
    have he := hp.pair i f
    simpa only [euclideanTrace,phase_eq,one_mul,wick_asFour,wick_chart] using! he

theorem scalar_reconstruction (h : arityLinearGrowth A) :
    ∃ Z : OSReconstructionAudit.Wightman 3, wickPair A.S Z.W ∧
      IntegrablePair A.S Z.W ∧
      ∀ V : OSReconstructionAudit.Family 3, wickPair A.S V → V = Z.W := by
  obtain ⟨B,⟨hb,hw⟩,_⟩ := tensor_os (axioms A h) (growth A h)
  obtain ⟨Z,hZ⟩ := (exact_range B).mp hw
  have hp := output A Z (hZ.symm ▸ hb)
  exact ⟨Z,hp,(integrable_pair_iff Z A.E0_linear).mp hp,
    fun _ hv => wick_unique_of_pair hv hp⟩

theorem scalar_comparator : OSReconstructionAudit.EToR 3 := by
  intro A h
  obtain ⟨Z,hp,_⟩ := scalar_reconstruction A h
  exact ⟨Z,hp⟩

#print axioms scalar_reconstruction
#print axioms scalar_comparator

end TensorOS.ScalarCheck
