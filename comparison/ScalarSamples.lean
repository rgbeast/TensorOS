module

public import ScalarQuantitative
public import ScalarReverse
public import TensorOS.RealDiagonalCriterion
public import TensorOS.CountableCriterion

@[expose] public section

/-!
# Scalar range and quantitative estimates via countable Euclidean tests

The scalar axioms put normalization in the optional growth record. The
two tests here therefore include it explicitly. All readings use the
original zero-diagonal domain of the scalar interface.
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
open OSReconstructionAudit (Wightman wickPair SchwingerFamily)

/-- Per-order condition involving the interpolation experiments. -/
def samples (F : SchwingerFamily 3) : Prop :=
  (∀ f, F 0 f = f.val 0) ∧
  ∀ n : ℕ, ∃ C N : ℕ, ∀ t ∈ Sampling.grid n, ∀ᶠ k in atTop,
    ‖F ((n+1)+(n+1)) (Sampling.test t k)‖ ≤ ((C:ℝ)+1) * Sampling.Target.budget t ^ N

/-- Uniform condition involving only unmodulated, normalized packets. -/
def diagonals (F : SchwingerFamily 3) : Prop :=
  (∀ f, F 0 f = f.val 0) ∧
  ∃ C b : ℕ, ∀ n : ℕ, 0 < n → ∀ t ∈ RealDiagonal.grid n, ∀ᶠ k in atTop,
    ‖F (n+n) (RealDiagonal.test t k)‖ ≤
      (((C:ℝ)+1)*RealDiagonal.budget t ^ b)^(n+n)

theorem full_iff (Z : Wightman 3) :
    FullBoundary (scalar A) (hierarchy Z) ↔ wickPair A.S Z.W := by
  refine ⟨output A Z,fun h => ?_⟩
  have hm : @scalar A = @Reverse.construct _ _ _ (distributions Z) := by
    funext n i
    apply ContinuousLinearMap.ext
    intro f
    have eq := (scalar_pair_iff A Z).mp h
    have hi : i = fun _ => label := funext fun _ => Scalar.unique_label _
    rw [hi,Reverse.construct_apply]
    exact congrArg (fun F : SchwingerFamily 3 => F n f) eq
  rw [hm]
  exact Reverse.full (distributions Z)

theorem scalar_samples_iff :
    samples A.S ↔ ∃ Z : Wightman 3, wickPair A.S Z.W := by
  constructor
  · rintro ⟨u,h⟩
    have e : Euclidean (scalar A) :=
      ⟨⟨fun _ => u,invariance A,reflection A,cluster A⟩,symmetry A⟩
    have hp : SampleBound (scalar A) := fun {n} _ => h n
    obtain ⟨B,⟨hb,hw⟩,_⟩ := sample_correspondence.mp ⟨e,hp⟩
    obtain ⟨Z,hZ⟩ := (exact_range B).mp hw
    exact ⟨Z,output A Z (hZ.symm ▸ hb)⟩
  · rintro ⟨Z,h⟩
    have hb := (full_iff A Z).mpr h
    have e := (hb.axioms (distributions Z)).1
    have hs : SampleBound (scalar A) := (sample_iff_temporal e.normalized e.invariance e.positive).mpr
      ((temporal_iff e.normalized e.invariance e.positive).mpr hb.extendsWord)
    exact ⟨e.normalized (fun _ => label),fun n => hs (fun _ : Fin (n+1) => label)⟩

theorem scalar_diagonal (h : diagonals A.S) :
    ∃ Z : Wightman 3, wickPair A.S Z.W ∧ OSReconstructionAudit.outputGrowth 3 Z.W ∧
      ∀ V : OSReconstructionAudit.Family 3, wickPair A.S V → V = Z.W := by
  obtain ⟨u,C,b,hb⟩ := h
  have e : Euclidean (scalar A) :=
    ⟨⟨fun _ => u,invariance A,reflection A,cluster A⟩,symmetry A⟩
  have hp : DiagonalGrowth (scalar A) :=
    fun _ _ => ⟨C,b,fun {n} hn _ _ => hb n hn⟩
  obtain ⟨B,⟨hB,hw,hg⟩,_⟩ := tensor_os_diagonal e hp
  obtain ⟨Z,hZ⟩ := (exact_range B).mp hw
  have hz := output A Z (hZ.symm ▸ hB)
  exact ⟨Z,hz,output_original Z (hZ.symm ▸ hg),fun _ hv => wick_unique_of_pair hv hz⟩

#print axioms full_iff
#print axioms scalar_samples_iff
#print axioms scalar_diagonal

end TensorOS.ScalarCheck
