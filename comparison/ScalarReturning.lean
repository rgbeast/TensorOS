module

public import ScalarTheorem
public import TensorOS.Correspondence

@[expose] public section

/-!
# Returning rank-zero tensor data to the unmodified scalar OS record

The reverse conversion accepts every sequence of Schwartz witnesses
for the reflected products in the upstream interface.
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
open TensorWightman.OS.ScalarBridge
variable {D : Distributions rank}

def values (D : Distributions rank) : OSReconstructionAudit.SchwingerFamily 3 :=
  fun n f => D (fun _ : Fin n => label) f

lemma values_eq (D : Distributions rank) (i : Fin n → Index rank) (f : ZeroTest n) :
    D i f = values D n f := by
  rw [show i = fun _ => label from funext fun k => Scalar.unique_label (i k)]
  rfl

lemma values_product (h : E3 D) (a b : Packet rank) (u : Test (a.size+b.size))
    (hu : osTensorRelation a.test b.test u) :
    values D (a.size+b.size) (ofClassical u) = reflectedForm D a b := by
  have he : u = osProduct a.test b.test :=
    SchwartzMap.ext fun z => (hu z).trans (relation _ _ z).symm
  subst u
  let σ := (turn a.size b.size).symm
  have hp : tsupport ⇑(osProduct a.test b.test) ⊆ {x | Injective x} :=
    permTest_support σ fun _ hx => (chronological_injective (a.ordered b hx)).comp σ.injective
  have hv : OSReconstructionAudit.vanishesOnDiagonal (osProduct a.test b.test) :=
    flat_off (f := osProduct a.test b.test) (fun _ hx => hp hx)
  let z : OSReconstructionAudit.ZeroTest 3 (a.size+b.size) := ⟨osProduct a.test b.test,hv⟩
  have hz : ofClassical (osProduct a.test b.test) = z := by
    classical
    simp [ofClassical,hv,z]
    rfl
  rw [hz,reflectedForm,parity_eq,one_mul]
  exact (values_eq D (a.word b ∘ σ) z).symm.trans (h (a.word b) σ (a.pair b) z fun _ => rfl)

theorem values_positive (e : Euclidean D) (F : OSReconstructionAudit.Borchers 3)
    (h : ∀ n, tsupport ⇑(F.funcs n) ⊆ orderedPositiveTimeRegion 3 n)
    (H : (n m : ℕ) → Test (n+m)) (hu : ∀ n m, osTensorRelation (F.funcs n) (F.funcs m) (H n m)) :
    0 ≤ (OSReconstructionAudit.osInnerProduct (values D) F F H).re := by
  let a : ℕ → Packet rank := fun n =>
    ⟨n,fun _ => label,F.funcs n,fun _ hx => support_iff.mpr (h _ hx)⟩
  have hr := E2.real e.positive (Finset.range (F.bound+1)) a (fun _ => 1)
  have he (n m : ℕ) : values D (n+m) (ofClassical (H n m)) = reflectedForm D (a n) (a m) :=
    values_product e.symmetry (a n) (a m) _ (hu n m)
  simpa only [OSReconstructionAudit.osInnerProduct,he,map_one,one_mul] using! hr

def scalarOS (e : Euclidean D) (hr : Reality D) : OS 3 where
  S := values D
  E0_tempered n := (D (fun _ : Fin n => label)).continuous
  E0_linear n := (D (fun _ : Fin n => label)).isLinear
  E0_reality n f g h := by
    have h' := hr (fun _ : Fin n => label) f g (fun x => by rw [theta_eq]; exact h x)
    rwa [parity_eq,one_mul] at h'
  E1_translation_invariant n v f g := e.invariance.translation (fun _ : Fin n => label) v f g
  E1_rotation_invariant n U h₁ h₂ f g he := by
    let i := fun _ : Fin n => label
    let _ := no_indices i
    have ht := e.invariance.rotation i U ⟨h₁,h₂⟩ f g he
    rw [Fintype.sum_unique,entry_eq,one_mul] at ht
    erw [values_eq D,values_eq D] at ht
    exact ht
  E2_reflection_positive := values_positive e
  E3_symmetric n σ f g h := by
    exact (e.symmetry (fun _ : Fin n => label) σ.symm f g h).symm
  E4_cluster n m f g ε he := by
    have hc := e.cluster (fun _ : Fin n => label) (fun _ : Fin m => label) f g ε he
    obtain ⟨R,hR,hs⟩ := hc
    refine ⟨R,hR,fun t ht hd g' hg a ha => ?_⟩
    have hu := hs t ht hd g' hg a ha
    erw [values_eq D,values_eq D,values_eq D] at hu
    exact hu

theorem scalar_os_eq (e : Euclidean D) (hr : Reality D) :
    @scalar (scalarOS e hr) = @D := by
  funext n i
  exact ContinuousLinearMap.ext fun f => (values_eq D i f).symm

end TensorOS.ScalarCheck
