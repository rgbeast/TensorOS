module

public import LiftReflection

@[expose] public section

/-!
# A canonical reflected representative for each bare four-family restriction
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

def restrictTags (P : CompactOS.Data namedRank) : Data :=
  fun _ a => P (readTag ∘ a)

theorem tags_spread (Y : Data) : restrictTags (spread Y) = Y := by
  funext n a
  exact LinearMap.ext (spread_read Y a)

lemma spread_factor (Y : Data) (i : Fin n → Index namedRank) (f : CoreTest n) :
    spread Y i f = amp i * spread Y (readTag ∘ (tagOf ∘ i)) f := by
  rw [spread_read]
  rfl

lemma sign_factor (i : Fin n → Index namedRank) :
    amp i * TensorOS.parity i =
      amp i * TensorOS.parity (readTag ∘ (tagOf ∘ i)) := by
  by_cases hi : amp i = 0
  · simp [hi]
  rw [read_parity,Complex.ofReal_prod]
  apply congrArg (amp i * ·)
  refine Finset.prod_congr rfl fun k _ => ?_
  have ht := parity_select (i k) (Finset.prod_ne_zero_iff.mp hi k (Finset.mem_univ _))
  rw [select_tag] at ht
  exact ht.symm

def projection (Y : Data) := restrictTags (hermitianPart (spread Y))

theorem project_spread (Y : Data) :
    @Eq (CompactOS.Data namedRank) (spread (projection Y)) (hermitianPart (spread Y)) := by
  funext n i
  apply LinearMap.ext
  intro f
  change amp i * hermitianPart (spread Y) (readTag ∘ (tagOf ∘ i)) f = _
  rw [part_apply,part_apply,dual_apply,dual_apply,spread_factor Y i f,
    spread_factor Y i (mirror n f),map_mul,amp_real]
  rw [mul_left_comm (TensorOS.parity i),← mul_assoc (amp i) (TensorOS.parity i),
    sign_factor]
  ring

variable {Y : Data}

theorem Bare.weak (h : Bare Y) : CompactOS.Weak (spread Y) := by
  obtain ⟨c,p⟩ := (bare_iff _).mp h
  obtain ⟨C,e,hc,hg⟩ := spread_channels.mpr c.shell
  exact ⟨c.unit,c.euclidean,p,channel_growth C e hc hg⟩

theorem Bare.realized (h : Bare Y) : Realized (projection Y) := by
  have a := h.weak.part
  rw [← project_spread] at a
  have c := ((bare_iff _).mp h).1
  have sh := part_channels (spread_channels.mpr c.shell)
  rw [← project_spread] at sh
  apply (intrinsic_iff _).mpr
  refine ⟨⟨a.unit,a.invariance,spread_channels.mp sh,?_⟩,a.positive⟩
  intro n i f hf
  have hg (x : Events n) : ((mirror n f).val x).im = 0 := by simp [mirror_apply,hf]
  change (hermitianPart (spread Y) (readTag ∘ i) f).im = _
  rw [part_apply,dual_apply,spread_read,spread_read,read_parity]
  simp [-Complex.ofReal_prod,c.real _ _ hf,c.real _ _ hg]

theorem fixed_iff (h : Bare Y) : projection Y = Y ↔ Realized Y := by
  constructor
  · intro e
    exact e ▸ h.realized
  intro hr
  unfold projection
  rw [part_eq_of_self_dual (compact_axioms (necessary hr)).self_dual,tags_spread]

theorem Bare.unique (h : Bare Y) :
    ∃! Z : Data, Realized Z ∧ CompactOS.Equivalent (spread Y) (spread Z) := by
  have eq := CompactOS.unique_part h.weak
  refine ⟨projection Y,⟨h.realized,?_⟩,?_⟩
  · rw [project_spread]
    exact (part_eq_iff h.weak h.weak.part.weak).mp (part_part _).symm
  rintro Z ⟨a,e⟩
  have hu := eq.unique (y₁ := spread Z) ⟨compact_axioms (necessary a),e⟩
    (y₂ := hermitianPart (spread Y)) ⟨h.weak.part,
      (part_eq_iff h.weak h.weak.part.weak).mp (part_part _).symm⟩
  rw [← tags_spread Z,hu]
  rfl

end Lift

#print axioms Lift.project_spread
#print axioms Lift.Bare.weak
#print axioms Lift.Bare.realized
#print axioms Lift.fixed_iff
#print axioms Lift.Bare.unique

end AperantonAudit
