module

public import LiftTheorem

@[expose] public section

/-!
# The two ranges differ exactly by the Hermitian requirement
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

variable {Y : Data} {X : Distributions namedRank}

lemma star_core (f : CoreTest n) : ∃ g : CoreTest n, ∀ x, g.val x = conj (f.val x) := by
  let u : Test n := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f.val
  have hu (x : Events n) : u x = conj (f.val x) := rfl
  have hs : tsupport ⇑u ⊆ tsupport ⇑f.val := by
    apply closure_mono
    intro x hx h
    exact hx (by rw [hu,h,map_zero])
  exact ⟨⟨u,f.property.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans f.property.2⟩,hu⟩

lemma real_star (L : CoreForm n)
    (h : ∀ f : CoreTest n, (∀ x, (f.val x).im = 0) → (L f).im = 0) (f g : CoreTest n)
    (e : ∀ x, g.val x = conj (f.val x)) : L g = conj (L f) := by
  have hr := h (f+g) (by
    intro x
    change (f.val x + g.val x).im = 0
    simp [e])
  have hi := h (Complex.I • (f-g)) (by
    intro x
    change (Complex.I * (f.val x - g.val x)).im = 0
    simp [e])
  simp only [map_add,map_smul,map_sub,smul_eq_mul,Complex.add_im,Complex.mul_im,
    Complex.sub_re,Complex.I_re,Complex.I_im,one_mul,zero_mul,zero_add] at hr hi
  exact Complex.ext (by simp; linarith) (by simp; linarith)

lemma Common.star (h : Common Y) (a : Fin n → Label) (f g : CoreTest n)
    (e : ∀ x, g.val x = conj (f.val x)) : Y n a g = conj (Y n a f) :=
  real_star _ (h.real a) _ _ e

theorem spread_channels : Shell.Channels (fun _ => spread Y) ↔ Shell.Channels Y := by
  constructor
  · rintro ⟨C,p,hc,hg⟩
    refine ⟨C ∘ readTag,p ∘ readTag,fun _ => hc _,?_⟩
    intro n hn a δ hd f hs
    rw [← spread_read]
    exact hg hn (readTag ∘ a) hd f hs
  rintro ⟨C,p,hc,hg⟩
  refine ⟨C ∘ tagOf,p ∘ tagOf,fun _ => hc _,?_⟩
  intro n hn i δ hd f hs
  change ‖amp i * Y n (tagOf ∘ i) f‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (amp_bound i)).trans
    (hg hn (tagOf ∘ i) hd f hs)

theorem Common.axioms (h : Common Y) (p : CompactOS.Positive (spread Y)) :
    CompactOS.Axioms (spread Y) := by
  obtain ⟨C,e,hc,hg⟩ := spread_channels.mpr h.shell
  exact ⟨h.unit,h.euclidean,p,channel_growth C e hc hg⟩

lemma read_parity (a : Fin n → Label) :
    TensorOS.parity (readTag ∘ a) = ((∏ k, tagThetaSign4D (a k) : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun k _ => by
    have he := parity_select (readTag (a k)) (by simp [coeff_read])
    rw [select_read] at he
    exact he.symm

theorem common_positive {Y : Data} (h : Common Y) (p : CompactOS.Positive (spread Y)) :
    Conditions Y := by
  obtain ⟨Z,⟨hz,b,_⟩,_⟩ := CompactOS.extension_iff.mp (h.axioms p)
  refine ⟨h,p,?_⟩
  intro n a f g hg
  obtain ⟨w,hw⟩ := star_core f
  have e : ∀ u : CoreTest n, Z (readTag ∘ a) (includeTest n u) = Y n a u := by
    intro u
    rw [← CompactOS.restrict_apply,← spread_read]
    exact congrArg (fun F : CompactOS.Data namedRank => F (readTag ∘ a) u) hz
  have he := E2.reality b.positive b.normalized b.invariance b.symmetry (readTag ∘ a)
    (includeTest n g) (includeTest n w) (by
      intro x
      rw [includeTest_val,includeTest_val,hw,hg]
      exact congrArg (conj ∘ f.val) (theta_twice x).symm)
  rw [e,e,h.star _ _ _ hw] at he
  have eq := congrArg (conj : ℂ → ℂ) he
  rw [starRingEnd_self_apply,map_mul,parity_conj,starRingEnd_self_apply,read_parity] at eq
  exact eq

theorem intrinsic_iff (Y : Data) :
    Realized Y ↔ Common Y ∧ CompactOS.Positive (spread Y) :=
  (realized_iff Y).trans ⟨fun h => ⟨h.toCommon,h.positive⟩,fun h => common_positive h.1 h.2⟩

theorem range_iff (Y : Data) :
    Realized Y ↔ Bare Y ∧ CompactOS.Positive (spread Y) := by
  rw [intrinsic_iff,bare_iff]
  exact ⟨fun ⟨h,p⟩ => ⟨⟨h,real_part p⟩,p⟩,fun ⟨h,p⟩ => ⟨h.1,p⟩⟩

end Lift

#print axioms Lift.spread_channels
#print axioms Lift.common_positive
#print axioms Lift.intrinsic_iff
#print axioms Lift.range_iff

end AperantonAudit
