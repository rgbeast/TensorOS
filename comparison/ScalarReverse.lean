module

public import ScalarReturning
public import TensorOS.PositiveDetermination

@[expose] public section

/-!
# Scalar reverse reconstruction with the tensor Schwinger constructor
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
open OSReconstructionAudit (Wightman wickPair)
open MeasureTheory

/-- Use the actual noncoincident Schwinger values obtained from the input Wightman family. -/
def schwinger (Z : Wightman 3) : OSReconstructionAudit.SchwingerFamily 3 :=
  fun n f => ∫ x, Reverse.point (distributions Z) (fun _ : Fin n => label) x * f.val x

def schwingerRecord (Z : Wightman 3) : OS 3 :=
  scalarOS (Reverse.euclidean (distributions Z)) (Reverse.reality (distributions Z))

theorem scalar_reverse (Z : Wightman 3) :
    ∃ A : OS 3, A.S = schwinger Z ∧ wickPair A.S Z.W ∧ IntegrablePair A.S Z.W ∧
      TensorOS.Normalized (scalar A) := by
  let h := distributions Z
  have he : @scalar (schwingerRecord Z) = @Reverse.construct _ _ _ h :=
    scalar_os_eq (Reverse.euclidean h) (Reverse.reality h)
  have hp := output (schwingerRecord Z) Z (by rw [he]; exact Reverse.full h)
  refine ⟨schwingerRecord Z,?_,hp,(integrable_pair_iff Z (schwingerRecord Z).E0_linear).mp hp,?_⟩
  · funext n f
    exact Reverse.construct_apply h (fun _ : Fin n => label) f
  · rw [he]
    exact Reverse.normalized h

/-- An arbitrary scalar Wick witness is fixed on the positive chamber.
Nothing is assumed about how its values are filled in outside the tube. -/
lemma scalar_positive_eq {C : OS 3} {Z : Wightman 3}
    (h : wickPair A.S Z.W) (k : wickPair C.S Z.W) (f : ZeroTest n)
    (hf : tsupport ⇑f.val ⊆ positiveTimes n) : A.S n f = C.S n f := by
  obtain ⟨G,hG⟩ := pair_iff.mp h n
  obtain ⟨H,hH⟩ := pair_iff.mp k n
  rw [hG.2 f,hH.2 f]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f.val x = 0
  · simp [hx]
  have ht := patch_domain (positiveTimes_iff.mp (hf (subset_tsupport _ hx)))
  exact congrArg (· * f.val x) (((BoundaryOf.recognized Z hG.1).1 ht).trans
    ((BoundaryOf.recognized Z hH.1).1 ht).symm)

theorem scalar_pair_iff (Z : Wightman 3) :
    wickPair A.S Z.W ↔ A.S = schwinger Z := by
  let C := schwingerRecord Z
  let w := distributions Z
  have hc : @scalar C = @Reverse.construct _ _ _ w :=
    scalar_os_eq (Reverse.euclidean w) (Reverse.reality w)
  have hp : FullBoundary (scalar C) (hierarchy Z) := by rw [hc]; exact Reverse.full w
  have he : C.S = schwinger Z := by
    funext n f
    exact Reverse.construct_apply w (fun _ : Fin n => label) f
  have hm := output C Z hp
  rw [← he]
  refine ⟨fun h => ?_,fun k => k.symm ▸ hm⟩
  have hd : @scalar C = @scalar A :=
    hp.positive_unique (invariance C).translation (invariance A) (symmetry A)
      (fun _ f _ ho => scalar_positive_eq C hm h f ho)
  funext n f
  exact congrArg (fun D : Distributions rank => D (fun _ : Fin n => label) f) hd.symm

/-- Equality with the fixed audit constructor reduces to an explicit identity.
This equivalence does not presuppose that its PET extension exists. -/
theorem fixed_reverse_iff : OSReconstructionAudit.RToE 3 ↔
    ∀ Z : Wightman 3, OSReconstructionAudit.constructSchwinger Z = schwinger Z := by
  constructor
  · intro h Z
    obtain ⟨C,hC,hp⟩ := h Z
    exact hC.symm.trans ((scalar_pair_iff C Z).mp hp)
  · intro h Z
    obtain ⟨C,hC,hp,_⟩ := scalar_reverse Z
    exact ⟨C,hC.trans (h Z).symm,hp⟩

#print axioms scalar_pair_iff
#print axioms fixed_reverse_iff
#print axioms scalar_os_eq
#print axioms scalar_reverse

end TensorOS.ScalarCheck
