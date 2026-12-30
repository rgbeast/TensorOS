module

public import NamedInput

@[expose] public section

/-!
# Pushforward of a tensor rotation to named channel coordinates

The contraction is one-to-one on the ordinary factors. On the extra
rank-four factor it sums the alternating tensor to a single component.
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

open Matrix
open TensorWightman.QFT.Scalar.TimeFirst (Mat)

lemma push_sum {B J : Fin n → Type} [∀ k, Fintype (B k)] [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] (p : ∀ k, B k → J k) (f : ∀ k, B k → ℂ)
    (W : ((k : Fin n) → J k) → ℂ) :
    (∑ b : ∀ k, B k, (∏ k, f k (b k)) * W (fun k => p k (b k))) =
      ∑ j : ∀ k, J k, (∏ k, ∑ u, if p k u = j k then f k u else 0) * W j := by
  symm
  simp only [Fintype.prod_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (fun k => p k (b k))]
  · simp only [↓reduceIte]
  · intro j _ hj
    have he : ∃ k, p k (b k) ≠ j k := by
      by_contra! hn
      exact hj (funext hn).symm
    obtain ⟨k,hk⟩ := he
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk),zero_mul]
  simp

abbrev groupOf : Named → A.SectorIdx
  | none => A.secPseudo
  | some s => sector A s

abbrev Dest (s : Named) := Fin (A.secDim (groupOf A s))

def project : (s : Named) → (Fin (namedRank s) → Fin 4) → Dest A s
  | none => fun _ => A.idxPseudo
  | some s => slots A s

def pos (i : Index namedRank) : Σ s, Fin (A.secDim s) :=
  ⟨groupOf A i.1,project A i.1 i.2⟩

lemma named_basis (i : Index namedRank) : A.basisChan (pos A i) = select i := by
  obtain ⟨s,u⟩ := i
  cases s with
  | none => exact A.hBasis_pseudo
  | some s => exact basis_eq A ⟨s,u⟩

def row (R : Rot) (s : Named) (u v : Fin (namedRank s) → Fin 4) :=
  (∏ k, (R.1 (v k) (u k) : ℂ)) * coeff ⟨s,v⟩

theorem push_row (R : Rot) (s : Named) (u : Fin (namedRank s) → Fin 4)
    (j : Dest A s) :
    (∑ v, if project A s v = j then row R s u v else 0) =
      coeff ⟨s,u⟩ * (A.D_so4 (groupOf A s) R j (project A s u) : ℂ) := by
  cases s with
  | none =>
    have hj : j = A.idxPseudo := A.hSecPseudo_dim _
    subst j
    have hu : Rotation R.1 := ⟨(mem_orthogonalGroup_iff' _ _).mp R.2.1,R.2.2⟩
    simp only [project,row,coeff,groupOf,↓reduceIte,A.hD_pseudo,Complex.ofReal_one,mul_one]
    exact Orientation.rotation R.1 hu u
  | some s =>
    rw [← Equiv.sum_comp (slots A s).symm]
    simp only [project,groupOf,Equiv.apply_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte,row,coeff,mul_one,one_mul]
    simpa only [Equiv.apply_symm_apply] using (real_power A s ((slots A s).symm j) u R).symm


include A in
theorem named_rotation (i : Fin n → Index namedRank) (U : Mat) (hu : Rotation U)
    (f g : CoreTest n) (hg : ∀ x, g.val x = f.val (fun k => U *ᵥ x k)) :
    (∑ b : Indices i, tensorEntry (liftMat U) i b * namedInput M (reindex i b) f) =
      namedInput M i g := by
  let R : Rot := ⟨U,(mem_orthogonalGroup_iff' _ _).mpr hu.1,hu.2⟩
  let a := fun k => pos A (i k)
  let p := fun k => project A (i k).1
  let W (j : ∀ k, Dest A (i k).1) :=
    M n (fun k => A.basisChan ⟨(a k).1,j k⟩) (convertTest n f)
  have ha : (fun k => A.basisChan (a k)) = select ∘ i := funext fun k => named_basis A (i k)
  have he := A.hSchwinger_so4_basis n a R (convertTest n f)
  have hf : offDiagO4N n ⟨R.1,R.2.1⟩ (convertTest n f) = convertTest n g :=
    Subtype.ext (SchwartzMap.ext fun x => (hg x).symm)
  rw [ha,hf] at he
  let q k := row R (i k).1 (i k).2
  calc
    _ = ∑ b : Indices i, (∏ k, q k (b k)) * W (fun k => p k (b k)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hw : W (fun k => p k (b k)) = input M select (reindex i b) f := by
        have hlabel : (fun k => A.basisChan ⟨(a k).1,p k (b k)⟩) =
            select ∘ reindex i b := funext fun k => named_basis A ((reindex i b) k)
        unfold W
        rw [hlabel]
        rfl
      rw [hw,named_apply,← mul_assoc]
      simp only [q,row,Finset.prod_mul_distrib]
      rfl
    _ = _ := by
      rw [push_sum p q W,named_apply]
      change _ = amp i * M n (select ∘ i) (convertTest n g)
      rw [he,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [p,q,push_row,Finset.prod_mul_distrib,Complex.ofReal_prod,mul_assoc]
      rfl

include A r in
theorem named_axioms : CompactOS.Axioms (namedInput M) :=
  ⟨named_unit A,⟨named_translation A,named_rotation A,named_symmetry A⟩,
    named_positive A r,named_growth A⟩

#print axioms named_rotation
#print axioms named_axioms
#print axioms push_sum
#print axioms push_row

end AperantonAudit
