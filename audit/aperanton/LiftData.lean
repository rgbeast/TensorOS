module

public import LiftParity

@[expose] public section

/-!
# Euclidean conditions on just the four distinguished families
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

abbrev Label := CurvatureChannelTag4D
abbrev Data := Shell.Forms Label
abbrev Family := ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ
abbrev ScalarPart := ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ

/-- Restrict a full family to the named component words. -/
def extract (M : Family) : Data :=
  fun n a => coreForms M n (embedTag4D ∘ a)

/-- Use the alternating four-form for the pseudo entry. -/
def spread (Y : Data) : CompactOS.Data namedRank :=
  fun {n} i => amp i • Y n (tagOf ∘ i)

lemma spread_read (Y : Data) (a : Fin n → Label) (f : CoreTest n) :
    spread Y (readTag ∘ a) f = Y n a f := by
  have e : tagOf ∘ (readTag ∘ a) = a := by
    funext k
    change tagOf (readTag (a k)) = _
    cases a k <;> rfl
  rw [spread,amp_read,e,one_smul]

lemma spread_extract (M : Family) :
    @Eq (CompactOS.Data namedRank) (spread (extract M)) (namedInput M) := by
  funext n i
  have he : embedTag4D ∘ (tagOf ∘ i) = select ∘ i :=
    funext fun k => (select_tag (i k)).symm
  unfold spread extract namedInput input coreForms
  rw [he]

/-- The extra reflection identity is the one used in the comparison. -/
def Covariance (M : Family) (t : FullChannelIdx4D → ℝ) :=
  ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, t (a j) : ℝ) : ℂ) * M n a F

def Realized (Y : Data) :=
  ∃ (s : ScalarPart) (M : Family) (t : FullChannelIdx4D → ℝ),
    Nonempty (MCTensorSO4System s M t) ∧ Covariance M t ∧ extract M = Y

def Bare (Y : Data) :=
  ∃ (s : ScalarPart) (M : Family) (t : FullChannelIdx4D → ℝ),
    Nonempty (MCTensorSO4System s M t) ∧ extract M = Y

def RealPart (Y : Data) :=
  ∀ {N : ℕ} (a : Fin N → CompactOS.Chain namedRank) (c : Fin N → ℂ),
    0 ≤ ∑ i, ∑ j, (conj (c i) * c j * CompactOS.gram (spread Y) (a i) (a j)).re

structure Common (Y : Data) : Prop where
  unit : UnitValue (spread Y)
  euclidean : Symmetries (spread Y)
  shell : Shell.Channels Y
  real : ∀ {n} (a : Fin n → Label) (f : CoreTest n),
    (∀ x, (f.val x).im = 0) → (Y n a f).im = 0

structure Conditions (Y : Data) extends Common Y where
  positive : CompactOS.Positive (spread Y)
  time : ∀ {n} (a : Fin n → Label) (f g : CoreTest n),
    (∀ x, g.val x = f.val (TensorOS.reflect ∘ x)) →
      Y n a g = ((∏ j, tagThetaSign4D (a j) : ℝ) : ℂ) * Y n a f

lemma time_apply (F : OffDiagSchwartzSubmodule n) (x : Events n) :
    (offDiagO4N n thetaMat4D F).val x = F.val (TensorOS.reflect ∘ x) := by
  change F.val (fun k => thetaMat4D.1 *ᵥ x k) = _
  apply congrArg F.val
  funext k j
  simp [thetaMat4D,Matrix.mulVec_diagonal,TensorOS.reflect,ite_mul]

include A in
theorem common : Common (extract M) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [spread_extract]
    exact named_unit A
  · rw [spread_extract]
    exact ⟨named_translation A,named_rotation A,named_symmetry A⟩
  · obtain ⟨C,p,hC,hg⟩ := native_channels A
    exact ⟨C ∘ embedTag4D,p ∘ embedTag4D,fun _ => hC _,
      fun hn i _ hδ f hs => hg hn (embedTag4D ∘ i) hδ f hs⟩
  · exact fun i f => A.hReal_mix _ (embedTag4D ∘ i) (convertTest _ f)

theorem necessary {Y : Data} (h : Realized Y) : Conditions Y := by
  obtain ⟨s,N,t,⟨B⟩,ht,rfl⟩ := h
  refine ⟨common B,?_,?_⟩
  · rw [spread_extract]
    exact named_positive B ht
  intro n i f g hg
  have he : convertTest n g = offDiagO4N n thetaMat4D (convertTest n f) :=
    Subtype.ext (SchwartzMap.ext fun x => (hg x).trans (time_apply (convertTest n f) x).symm)
  change N n (embedTag4D ∘ i) (convertTest n g) = _
  rw [he,ht]
  simp only [Function.comp_apply,B.hθ_tag]
  rfl

def forget : FullChannelIdx4D → Label := Sum.elim id (fun _ => .scalar0pp)

@[simp] lemma forget_tag (a : Label) : forget (embedTag4D a) = a := rfl

def Kept (i : Fin n → FullChannelIdx4D) := ∀ k, embedTag4D (forget (i k)) = i k

lemma kept_eq (i : Fin n → FullChannelIdx4D) : Kept i ↔ ∃ a, embedTag4D ∘ a = i := by
  constructor
  · exact fun h => ⟨forget ∘ i,funext h⟩
  rintro ⟨a,rfl⟩
  exact fun _ => rfl

open scoped Classical in
def fill (Y : Data) : Family :=
  fun n i => if Kept i then (Y n (forget ∘ i)).comp (convertTest n).symm.toLinearMap else 0

theorem fill_read (Y : Data) (i : Fin n → Label) (F : OffDiagSchwartzSubmodule n) :
    fill Y n (embedTag4D ∘ i) F = Y n i ((convertTest n).symm F) := by
  rw [fill,ite_eq_left ((kept_eq _).mpr ⟨i,rfl⟩)]
  rfl

theorem fill_zero (Y : Data) {i : Fin n → FullChannelIdx4D} (h : ¬ Kept i) :
    fill Y n i = 0 := ite_eq_right h

theorem fill_left (Y : Data) : extract (fill Y) = Y := by
  funext n i
  exact LinearMap.ext fun f => fill_read Y i (convertTest n f)

lemma fill_named (Y : Data) :
    @Eq (CompactOS.Data namedRank) (namedInput (fill Y)) (spread Y) := by
  rw [← spread_extract,fill_left]

end Lift

#print axioms Lift.spread_extract
#print axioms Lift.necessary
#print axioms Lift.fill_left
#print axioms Lift.fill_named

end AperantonAudit
