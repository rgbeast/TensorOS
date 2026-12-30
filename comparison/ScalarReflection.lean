module

public import ScalarInput

@[expose] public section

/-!
# Converting a reflected tensor into the OS-I left-block convention

We use a full-Schwartz extension only as a linear algebra device. Every
term fed to OS reflection positivity is proved flat independently.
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

open OSReconstructionAudit (osTensorRelation orderedPositiveTimeRegion)
open OSReconstructionAudit.ZeroTest (ofClassical)

lemma support_iff {x : Events n} : x ∈ positiveTimes n ↔ x ∈ orderedPositiveTimeRegion 3 n :=
  ⟨fun h i => ⟨h.2 i,fun _ hij => h.1 hij⟩,fun h =>
    ⟨fun {i j} hij => (h i).2 j hij,fun i => (h i).1⟩⟩

def turn (n m : ℕ) : Equiv.Perm (Fin (n+m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv)

def osProduct (f : Test n) (g : Test m) : Test (n+m) :=
  permTest (turn n m).symm (reflectedProduct f g)

theorem relation (f : Test n) (g : Test m) : osTensorRelation f g (osProduct f g) := by
  intro x
  change reflectedProduct f g (x ∘ turn n m) = _
  have h : first n m (x ∘ turn n m) = theta (x ∘ Fin.castAdd m) := by
    funext i
    simp [theta,first,turn]
  have k : second n m (x ∘ turn n m) = x ∘ Fin.natAdd n := by
    funext i
    simp [second,turn]
  rw [reflected_apply,h,k,theta_eq]
  rfl

def form (A : OS 3) (f : Test n) (g : Test m) : ℂ :=
  Local.extension (dist A _) (reflectedProduct f g)

lemma form_eq (a b : Packet rank) :
    form A a.test b.test = reflectedForm (scalar A) a b := by
  rw [reflectedForm,parity_eq,one_mul]
  exact Local.extension_apply (dist A _) (a.pair b)

lemma form_os {f : Test n} {g : Test m} (hf : tsupport ⇑f ⊆ positiveTimes n)
    (hg : tsupport ⇑g ⊆ positiveTimes m) :
    A.S (n+m) (ofClassical (osProduct f g)) = form A f g := by
  let a : Packet rank := ⟨n,fun _ => label,f,hf⟩
  let b : Packet rank := ⟨m,fun _ => label,g,hg⟩
  have hp : tsupport ⇑(osProduct f g) ⊆ {x | Injective x} :=
    permTest_support (turn n m).symm fun _ hx =>
      (chronological_injective (a.ordered b hx)).comp (turn n m).symm.injective
  have hv : OSReconstructionAudit.vanishesOnDiagonal (osProduct f g) :=
    flat_off (f := osProduct f g) (fun _ hx => hp hx)
  let z : OSReconstructionAudit.ZeroTest 3 (n+m) := ⟨osProduct f g,hv⟩
  have he : ofClassical (osProduct f g) = z := by
    classical
    simp [ofClassical,hv,z]
    rfl
  rw [he]
  exact (A.E3_symmetric (n+m) (turn n m) (a.pair b) z fun _ => rfl).symm.trans
    (Local.extension_apply (dist A _) (a.pair b)).symm

theorem sequence_positive (F : OSReconstructionAudit.Borchers 3)
    (h : ∀ n, tsupport ⇑(F.funcs n) ⊆ positiveTimes n) :
    0 ≤ (∑ n ∈ Finset.range (F.bound+1), ∑ m ∈ Finset.range (F.bound+1),
      form A (F.funcs n) (F.funcs m)).re := by
  have he := A.E2_reflection_positive F (fun n _ hx => support_iff.mp (h n hx))
    (fun n m => osProduct (F.funcs n) (F.funcs m)) (fun _ _ => relation _ _)
  simpa only [OSReconstructionAudit.osInnerProduct,form_os A (h _) (h _)] using he

end TensorOS.ScalarCheck
