module

public import LiftPositive

@[expose] public section

/-!
# Recover the slotwise rotation law from the Cartesian axiom
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ClaySpecSmearedField4D Aperanton.LatticeGaugeModel4D
open Aperanton.OSGlobalPoincareGroupLaw4D Aperanton.OSRealTime
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open TensorWightman TensorWightman.QFT TensorOS TensorOS.CompactOS
open TensorWightman.QFT.Scalar.TimeFirst (Test Events square spaceSq transport)
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.ComponentData (Indices reindex Kernels Kinematics)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace AperantonAudit

variable {n m : ℕ} {Tag : Type} {ρ : Tag → ℕ}
  {S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ : FullChannelIdx4D → ℝ} {σ : Index ρ → FullChannelIdx4D}
  (A : MCTensorSO4System S M θ)
  (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)

open Aperanton.LorentzForwardTube4D Matrix
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
namespace Lift

def pack : (s : Named) → (Fin (namedRank s) → Fin 4) → Slot s
  | none => fun _ => pseudoSlot
  | some s => enc (some s)

def pick (i : Index namedRank) : Key := ⟨i.1,pack i.1 i.2⟩

lemma basis_pick (i : Index namedRank) : basis (pick i) = select i := by
  rcases i with ⟨_|s,u⟩
  · exact basis_enc none Fin.elim0
  have e := basis_enc (some s) u
  cases s <;> exact e

lemma pick_read (u : Key) : pick (readTag (label u)) = u := by
  apply basis.injective
  rw [basis_pick,select_read]
  rfl

lemma compress (R : Rot) (s : Named) (u : Fin (namedRank s) → Fin 4)
    (j : Slot s) :
    (∑ v, if pack s v = j then row R s u v else 0) =
      coeff ⟨s,u⟩ * (D s R j (pack s u) : ℂ) := by
  cases s with
  | none =>
    rw [pseudo_one j,D_empty _ rfl]
    have hu : Rotation R.1 := ⟨(mem_orthogonalGroup_iff' _ _).mp R.2.1,R.2.2⟩
    simp only [pack,row,coeff,↓reduceIte,Complex.ofReal_one,mul_one]
    exact Orientation.rotation R.1 hu u
  | some s =>
    rw [← Equiv.sum_comp (enc (some s)).symm]
    simp only [pack,Equiv.apply_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte,row,coeff,mul_one,one_mul]
    change _ = ((∏ k, R.1 ((enc (some s)).symm j k)
      ((enc (some s)).symm (enc (some s) u) k) : ℝ) : ℂ)
    rw [Equiv.symm_apply_apply,Complex.ofReal_prod]

def series (M : Family) (a : Fin n → Key) (R : Rot) (F : OffDiagSchwartzSubmodule n) :=
  ∑ j : ∀ k, Slot (a k).1, ((∏ k, D (a k).1 R (j k) (a k).2 : ℝ) : ℂ) *
    M n (fun k => basis ⟨(a k).1,j k⟩) F

theorem contraction (M : Family) (i : Fin n → Index namedRank)
    (R : Rot) (f : CoreTest n) :
    (∑ b : Indices i, tensorEntry (liftMat R.val) i b * namedInput M (reindex i b) f) =
      amp i * series M (pick ∘ i) R (convertTest _ f) := by
  let p k := pack (i k).1
  let q k := row R (i k).1 (i k).2
  let V (j : ∀ k, Slot (i k).1) :=
    M n (fun k => basis ⟨(i k).1,j k⟩) (convertTest n f)
  calc
    _ = ∑ b : Indices i, (∏ k, q k (b k)) * V (fun k => p k (b k)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hv : V (fun k => p k (b k)) = input M select (reindex i b) f := by
        have he : (fun k => basis ⟨(i k).1,p k (b k)⟩) =
            select ∘ reindex i b := funext fun k => basis_pick ((reindex i b) k)
        unfold V
        rw [he]
        rfl
      rw [hv,named_apply,← mul_assoc]
      simp only [q,row,Finset.prod_mul_distrib]
      rfl
    _ = _ := by
      rw [push_sum p q V,series, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [p,q,compress,Finset.prod_mul_distrib,Complex.ofReal_prod,mul_assoc]
      rfl

lemma rotate_read (M : Family) (h : Symmetries (namedInput M))
    (i : Fin n → Index namedRank) (hi : amp i = 1) (R : Rot)
    (F : OffDiagSchwartzSubmodule n) :
    M n (fun k => basis ((pick ∘ i) k)) (offDiagO4N n ⟨R.1,R.2.1⟩ F) =
      series M (pick ∘ i) R F := by
  have hu : Rotation R.1 := ⟨(mem_orthogonalGroup_iff' _ _).mp R.2.1,R.2.2⟩
  have e := h.rotation i R.val hu ((convertTest n).symm F)
    ((convertTest n).symm (offDiagO4N n ⟨R.1,R.2.1⟩ F)) (fun _ => rfl)
  rw [contraction,named_apply,hi,one_mul,one_mul] at e
  have hb : (fun k => basis ((pick ∘ i) k)) = select ∘ i := funext fun k => basis_pick (i k)
  rw [hb]
  exact e.symm

theorem fill_rotation {Y : Data} (h : Common Y) (u : Fin n → Key) (R : Rot)
    (F : OffDiagSchwartzSubmodule n) :
    fill Y n (fun k => basis (u k)) (offDiagO4N n ⟨R.1,R.2.1⟩ F) =
      series (fill Y) u R F := by
  have he : Symmetries (namedInput (fill Y)) := by rw [fill_named]; exact h.euclidean
  have e := rotate_read (fill Y) he _ (amp_read (label ∘ u)) R F
  rw [show pick ∘ (readTag ∘ (label ∘ u)) = u from funext fun k => pick_read (u k)] at e
  exact e

end Lift

#print axioms Lift.pick_read
#print axioms Lift.compress
#print axioms Lift.contraction
#print axioms Lift.fill_rotation

end AperantonAudit
