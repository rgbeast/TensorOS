module

public import LiftReflection

@[expose] public section

/-!
# One scalar and a pseudoscalar copy of a Gaussian word hierarchy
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

def atom (z : ℂ) : Label → ℂ
  | .scalar0pp => 1
  | .pseudoscalar0mp => z
  | _ => 0

def polar (z : ℂ) (i : Index namedRank) := coeff i * atom z (tagOf i)
def mult (z : ℂ) (i : Fin n → Index namedRank) := ∏ k, polar z (i k)

lemma polar_row (z : ℂ) (i : Index namedRank) (U : Mat) (hu : Rotation U) :
    (∑ b : Fin (namedRank i.1) → Fin 4, (∏ l, (U (b l) (i.2 l) : ℂ)) *
      polar z ⟨i.1,b⟩) = polar z i := by
  rcases i with ⟨_|s,u⟩
  · simp only [polar,coeff,tagOf,atom,← mul_assoc,← Finset.sum_mul]
    rw [Orientation.rotation U hu]
  cases s <;> simp [namedRank,rank,polar,coeff,tagOf,atom]

lemma mult_eigen (z : ℂ) (i : Fin n → Index namedRank) (U : Mat) (hu : Rotation U) :
    (∑ b : Indices i, tensorEntry (liftMat U) i b * mult z (reindex i b)) = mult z i := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun k (_ : k ∈ Finset.univ) => polar_row z (i k) U hu)
  rw [Fintype.prod_sum] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun b _ => (Finset.prod_mul_distrib).symm

lemma mult_join (z : ℂ) (i : Fin n → Index namedRank) (j : Fin m → Index namedRank) :
    mult z (joined i j) = mult z i * mult z j := by
  change (∏ k, (polar z ∘ (Lists.Cut.atLength n m).join i j) k) = _
  rw [Lists.Cut.join_map,Lists.Cut.prod_join]
  rfl

lemma polar_dual (z : ℂ) (i : Index namedRank) :
    (∏ l, signIndex (i.2 l)) * polar z i = conj (polar (-conj z) i) := by
  rcases i with ⟨_|s,u⟩
  · by_cases h : Orientation.volume u = 0
    · simp [polar,coeff,h]
    rw [Orientation.time_sign h]
    simp [polar,coeff,tagOf,atom]
  cases s <;> simp [namedRank,rank,polar,coeff,tagOf,atom]

lemma mult_dual (z : ℂ) (i : Fin n → Index namedRank) :
    TensorOS.parity i * mult z i = conj (mult (-conj z) i) := by
  rw [TensorOS.parity,mult,mult,← Finset.prod_mul_distrib,map_prod]
  exact Finset.prod_congr rfl fun k _ => polar_dual z (i k)

def base (p n : ℕ) : CoreForm n :=
  CompactOS.restrict (Gaussian.hierarchy p) (fun _ : Fin n => Scalar.label)

def model (p : ℕ) (z : ℂ) : Data :=
  fun n a => (∏ k, atom z (a k)) • base p n

lemma model_read (p : ℕ) (z : ℂ) (i : Fin n → Index namedRank) (f : CoreTest n) :
    spread (model p z) i f = mult z i * base p n f := by
  change amp i * ((∏ k, atom z (tagOf (i k))) * base p n f) = _
  rw [← mul_assoc,mult]
  simp only [polar,Finset.prod_mul_distrib,amp]

theorem base_axioms (p : ℕ) :
    CompactOS.Axioms (CompactOS.restrict (Gaussian.hierarchy p)) :=
  CompactOS.axioms_iff.mpr ⟨(Gaussian.euclidean p).basic,Gaussian.original p⟩

lemma base_any (p : ℕ) (i : Fin n → Index Scalar.rank) :
    CompactOS.restrict (Gaussian.hierarchy p) i = base p n := by
  rw [show i = fun _ => Scalar.label from funext fun _ => Scalar.unique_label _]
  rfl

theorem model_unit (p : ℕ) (z : ℂ) : UnitValue (spread (model p z)) := by
  intro a f
  rw [model_read,mult,Finset.prod_of_isEmpty,one_mul]
  exact (base_axioms p).unit _ _

theorem model_euclidean (p : ℕ) (z : ℂ) : Symmetries (spread (model p z)) := by
  have h := (base_axioms p).invariance
  constructor
  · intro n i v f g he
    rw [model_read,model_read]
    exact congrArg (mult z i * ·) (h.translation (fun _ => Scalar.label) v f g he)
  · intro n i U hu f g he
    let a := fun _ : Fin n => Scalar.label
    have hv := h.rotation a U hu f g he
    have : Unique (Indices a) := by unfold Indices; infer_instance
    rw [Fintype.sum_unique,base_any,base_any] at hv
    simp [tensorEntry,Scalar.rank] at hv
    simp only [model_read,← mul_assoc,← Finset.sum_mul,mult_eigen z i U hu,hv]
  intro n i σ f g he
  have hσ : mult z (i ∘ σ) = mult z i := Equiv.prod_comp σ (fun k => polar z (i k))
  rw [model_read,model_read,hσ]
  exact congrArg (mult z i * ·) (h.symmetry (fun _ => Scalar.label) σ f g he)

end Lift

#print axioms Lift.mult_eigen
#print axioms Lift.mult_dual
#print axioms Lift.model_read
#print axioms Lift.model_euclidean

end AperantonAudit
