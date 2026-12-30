module

public import NamedSpace
public import Exclusion

@[expose] public section

/-!
# An independent four-sector basis for constructing external systems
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

/-- In the native representation the pseudo channel has dimension one.
It is converted to a four-form only on the Cartesian side. -/
abbrev order : Named → ℕ
  | none => 0
  | some s => rank s

abbrev Slots (s : Named) := Fin (order s) → Fin 4
abbrev dim (s : Named) := Fintype.card (Slots s)
abbrev Slot (s : Named) := Fin (dim s)
abbrev Key := Σ s : Named, Slot s

def enc (s : Named) : Slots s ≃ Slot s := Fintype.equivFin _
def dec (s : Named) : Slot s ≃ Slots s := (enc s).symm

def raw : CurvatureChannelTag4D → Σ s : Named, Slots s
  | .scalar0pp => ⟨some .scalar,Fin.elim0⟩
  | .pseudoscalar0mp => ⟨none,Fin.elim0⟩
  | .stress2pp i j => ⟨some .stress,![i,j]⟩
  | .curvQuad i j k l => ⟨some .curvature,![i,j,k,l]⟩

def tag : (Σ s : Named, Slots s) → CurvatureChannelTag4D
  | ⟨none,_⟩ => .pseudoscalar0mp
  | ⟨some .scalar,_⟩ => .scalar0pp
  | ⟨some .stress,u⟩ => .stress2pp (u 0) (u 1)
  | ⟨some .curvature,u⟩ => .curvQuad (u 0) (u 1) (u 2) (u 3)

def tags : (Σ s : Named, Slots s) ≃ CurvatureChannelTag4D where
  toFun := tag
  invFun := raw
  left_inv := by
    rintro ⟨_|s,u⟩
    · change Sigma.mk (β := Slots) none Fin.elim0 = _
      exact congrArg (Sigma.mk (β := Slots) none) (Subsingleton.elim _ _)
    cases s with
    | scalar =>
      exact congrArg (Sigma.mk (β := Slots) (some .scalar)) (Subsingleton.elim _ _)
    | stress =>
      exact congrArg (Sigma.mk (β := Slots) (some .stress))
        ((finTwoArrowEquiv (Fin 4)).symm_apply_apply u)
    | curvature =>
      exact congrArg (Sigma.mk (β := Slots) (some .curvature)) (four.symm_apply_apply u)
  right_inv t := by cases t <;> rfl

def label : Key ≃ CurvatureChannelTag4D := (Equiv.sigmaCongrRight dec).trans tags

def basis : Key ↪ FullChannelIdx4D := label.toEmbedding.trans embedTag4D

def theta : FullChannelIdx4D → ℝ := Sum.elim tagThetaSign4D (fun _ => 1)

lemma signs (t : FullChannelIdx4D) : theta t * theta t = 1 := by
  cases t with
  | inl t => exact tagThetaSign4D_sq_one t
  | inr t => exact one_mul _

lemma dichotomy (t : FullChannelIdx4D) : theta t = 1 ∨ theta t = -1 :=
  sq_eq_one_iff.mp ((sq _).trans (signs t))

open scoped Classical in
def expand : FullChannelIdx4D → (Key →₀ ℝ)
  | .inl t => Finsupp.single (label.symm t) 1
  | .inr _ => 0

lemma singleton (u : Key) : expand (basis u) = Finsupp.single u 1 := by
  change Finsupp.single (label.symm (label u)) 1 = _
  rw [Equiv.symm_apply_apply]

lemma only (t : FullChannelIdx4D) (u : Key) (h : u ∈ (expand t).support) : basis u = t := by
  cases t with
  | inl t =>
    simp [expand] at h
    subst u
    exact congrArg embedTag4D (label.apply_symm_apply t)
  | inr t => simp [expand] at h

abbrev scalar := some Sector.scalar
abbrev stress := some Sector.stress
abbrev curvature := some Sector.curvature

def zeroSlot : Slot scalar := enc scalar Fin.elim0
def pseudoSlot : Slot none := enc none Fin.elim0
def e2 := (finTwoArrowEquiv (Fin 4)).symm.trans (enc stress)
def e4 := four.symm.trans (enc curvature)

lemma basis_enc (s : Named) (a : Slots s) :
    basis ⟨s,enc s a⟩ = embedTag4D (tag ⟨s,a⟩) := by
  change embedTag4D (tag ⟨s,(enc s).symm (enc s a)⟩) = _
  rw [Equiv.symm_apply_apply]

lemma scalar_one (i : Slot scalar) : i = zeroSlot :=
  (enc scalar).symm.injective (Subsingleton.elim _ _)

lemma pseudo_one (i : Slot none) : i = pseudoSlot :=
  (enc none).symm.injective (Subsingleton.elim _ _)

end Lift

#print axioms Lift.signs
#print axioms Lift.dichotomy
#print axioms Lift.singleton
#print axioms Lift.only
#print axioms Lift.basis_enc

end AperantonAudit
