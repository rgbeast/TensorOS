module

public import StateSpace

@[expose] public section

/-!
# The four named channels, including the pseudoscalar

An extra rank-four field is the volume tensor times the pseudoscalar.
Every given channel is read back at a component of coefficient one.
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

open Wightman.Multiplet (multiplier phase)

/-- The value none designates the alternating tensor sector. -/
abbrev Named := Option Sector

abbrev namedRank : Named → ℕ
  | none => 4
  | some s => rank s

def readTag : CurvatureChannelTag4D → Index namedRank
  | .scalar0pp => ⟨some .scalar,Fin.elim0⟩
  | .stress2pp i j => ⟨some .stress,![i,j]⟩
  | .curvQuad i j k l => ⟨some .curvature,![i,j,k,l]⟩
  | .pseudoscalar0mp => ⟨none,id⟩

def select : Index namedRank → FullChannelIdx4D
  | ⟨none,_⟩ => embedTag4D .pseudoscalar0mp
  | ⟨some s,u⟩ => channel ⟨s,u⟩

def coeff : Index namedRank → ℂ
  | ⟨none,u⟩ => (Orientation.volume u : ℂ)
  | ⟨some _,_⟩ => 1

def amp (i : Fin n → Index namedRank) : ℂ := ∏ k, coeff (i k)

theorem select_read (t : CurvatureChannelTag4D) : select (readTag t) = embedTag4D t := by
  cases t <;> rfl

theorem coeff_read (t : CurvatureChannelTag4D) : coeff (readTag t) = 1 := by
  cases t <;> simp [readTag,coeff,Orientation.unit]

theorem read_select (a : Fin n → CurvatureChannelTag4D) :
    select ∘ (readTag ∘ a) = embedTag4D ∘ a := funext fun k => select_read (a k)

theorem amp_read (a : Fin n → CurvatureChannelTag4D) : amp (readTag ∘ a) = 1 := by
  simp [amp,coeff_read]

lemma coeff_bound (v : Index namedRank) : ‖coeff v‖ ≤ 1 := by
  obtain ⟨s,u⟩ := v
  cases s with
  | some => simp [coeff]
  | none => simpa only [coeff,Complex.norm_real,Real.norm_eq_abs] using Orientation.bound u

lemma coeff_real (v : Index namedRank) : conj (coeff v) = coeff v := by
  obtain ⟨s,u⟩ := v
  cases s <;> simp [coeff]

lemma amp_bound (i : Fin n → Index namedRank) : ‖amp i‖ ≤ 1 := by
  rw [amp,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => coeff_bound _)

theorem amp_real (i : Fin n → Index namedRank) : conj (amp i) = amp i := by
  simp [amp,coeff_real]

lemma amp_join (i : Fin n → Index namedRank) (j : Fin m → Index namedRank) :
    amp (joined i j) = amp i * amp j := by
  change (∏ k, (coeff ∘ (Lists.Cut.atLength n m).join i j) k) = _
  rw [Lists.Cut.join_map,Lists.Cut.prod_join]
  rfl

include A in
lemma named_sign (i : Index namedRank) (h : coeff i ≠ 0) :
    (θ (select i) : ℂ) = ∏ l, signIndex (i.2 l) := by
  obtain ⟨s,u⟩ := i
  cases s with
  | some s => exact channel_parity A ⟨s,u⟩
  | none =>
    have hu : Orientation.volume u ≠ 0 := fun e => h (by simp [coeff,e])
    rw [Orientation.time_sign hu]
    simp [select,A.hθ_tag,tagThetaSign4D]

lemma named_phase (θ : FullChannelIdx4D → ℝ) (i : Index namedRank) (h : coeff i ≠ 0) :
    fullWickPhase4D (canonicalWickPhaseInr θ) (select i) * phase i = 1 := by
  obtain ⟨s,u⟩ := i
  cases s with
  | some s => exact channel_compatible θ ⟨s,u⟩
  | none =>
    have hu : Orientation.volume u ≠ 0 := fun e => h (by simp [coeff,e])
    change fullWickPhase4D _ (embedTag4D .pseudoscalar0mp) * (∏ l, multiplier (u l)) = 1
    rw [Orientation.wick_phase hu]
    simp [tagWickPhase,Complex.I_mul_I]

lemma read_scale (θ : FullChannelIdx4D → ℝ) (a : Fin n → CurvatureChannelTag4D) :
    scale θ select (readTag ∘ a) = 1 := by
  unfold scale weight factors
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => named_phase θ (readTag (a k)) (by simp [coeff_read])

#print axioms select_read
#print axioms amp_read
#print axioms amp_bound
#print axioms named_sign
#print axioms read_scale

end AperantonAudit
