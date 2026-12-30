module

public import Definitions
public import TensorOS.RealPositivity
public import TensorOS.FullPairing

@[expose] public section

/-!
# Reading the original scalar OS data as a rank-zero hierarchy

The two zero-diagonal test spaces are definitionally equal. Reflection
positivity on sequences is handled separately.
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

theorem zero_test_eq (n : ℕ) : ZeroTest n = OSReconstructionAudit.ZeroTest 3 n := rfl

def dist (A : OS 3) (n : ℕ) : ZeroTest n →L[ℂ] ℂ where
  toFun := A.S n
  map_add' := (A.E0_linear n).map_add
  map_smul' := (A.E0_linear n).map_smul
  cont := A.E0_tempered n

def scalar (A : OS 3) : Distributions rank := fun {n} _ => dist A n

abbrev no_indices (i : Fin n → Index rank) : Unique (Indices i) := by
  unfold Indices
  infer_instance

lemma parity_eq (i : Fin n → Index rank) : parity i = 1 := by
  simp [parity,rank]

lemma phase_eq (i : Fin n → Index rank) : factors i = 1 := by
  simp [factors,Wightman.Multiplet.phase,rank]

lemma entry_eq (U : CMat) (i : Fin n → Index rank) (b : Indices i) :
    tensorEntry U i b = 1 := by
  simp [tensorEntry,rank]

lemma theta_eq (x : Events n) : theta x = OSReconstructionAudit.timeReflectionN 3 x := by
  funext i k
  change (if k = 0 then -x i k else x i k) = (if k = 0 then -x i 0 else x i k)
  by_cases hk : k = 0 <;> simp [hk]

theorem reality : Reality (scalar A) := by
  intro n i f g he
  rw [parity_eq,one_mul]
  exact A.E0_reality n f g fun x => (he x).trans (by rw [theta_eq])

theorem invariance : E1 (scalar A) where
  translation := fun _ => A.E1_translation_invariant _
  rotation := by
    intro n i U hu f g he
    let _ := no_indices i
    rw [Fintype.sum_unique,entry_eq,one_mul]
    exact A.E1_rotation_invariant _ U hu.1 hu.2 f g he

theorem symmetry : E3 (scalar A) :=
  fun _ σ f g h => (A.E3_symmetric _ σ.symm f g h).symm

theorem cluster : E4 (scalar A) :=
  fun _ _ f g => A.E4_cluster _ _ f g

theorem normalized (h : arityLinearGrowth A) : TensorOS.Normalized (scalar A) :=
  fun _ => h.normalized_zero

theorem growth (h : arityLinearGrowth A) : OSGrowth (scalar A) :=
  fun _ _ => ⟨h.sobolev_index,h.alpha,h.beta,h.gamma,h.alpha_pos,h.beta_pos,
    fun _ _ _ => h.growth_estimate _⟩

end TensorOS.ScalarCheck
