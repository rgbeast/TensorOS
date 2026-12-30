module

public import LiftModel

@[expose] public section

/-!
# Scalar reflection form and two conjugate Cartesian copies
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

open TensorOS.Separated

abbrev Track := CompactOS.Chain namedRank

def down (a : Track) : CompactOS.Chain Scalar.rank := ⟨a.size,fun _ => Scalar.label,a.slab⟩

lemma core_gram (p : ℕ) (a b : Track) :
    gram (CompactOS.restrict (Gaussian.hierarchy p)) (down a) (down b) =
      base p _ (a.pair b) := by
  rw [CompactOS.gram,base_any]
  have h : TensorOS.parity (down a).labels = 1 := by
    simp [TensorOS.parity,Scalar.rank]
  rw [h,one_mul]
  rfl

lemma model_gram (p : ℕ) (z : ℂ) (a b : Track) :
    gram (spread (model p z)) a b = conj (mult (-conj z) a.labels) * mult z b.labels *
      gram (CompactOS.restrict (Gaussian.hierarchy p)) (down a) (down b) := by
  rw [core_gram,CompactOS.gram,model_read,mult_join,← mul_assoc,← mul_assoc,mult_dual]

theorem model_positive (p : ℕ) {z : ℂ} (hz : -conj z = z) :
    CompactOS.Positive (spread (model p z)) := by
  intro J s a c
  obtain ⟨b,hb,he⟩ := (base_axioms p).positive s (down ∘ a)
    (fun k => c k * mult z (a k).labels)
  refine ⟨b,hb,Eq.trans ?_ he⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [model_gram,hz,map_mul]
  simp only [Function.comp_apply]
  ring

theorem base_star (p : ℕ) (f g : CoreTest n)
    (e : ∀ x, g.val x = conj (f.val x)) : base p n g = conj (base p n f) := by
  rw [base,CompactOS.restrict_apply,CompactOS.restrict_apply,(Gaussian.full p).pair,
    (Gaussian.full p).pair,← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp [e,Gaussian.density])

lemma base_real (p : ℕ) {f : CoreTest n} (hf : ∀ x, (f.val x).im = 0) :
    conj (base p n f) = base p n f :=
  (base_star p f f (fun x => Complex.ext (by simp) (by simp [hf]))).symm

theorem base_nonzero (p : ℕ) : ∃ f : CoreTest 2, base p 2 f ≠ 0 := by
  by_contra! h
  let i := fun _ : Fin 2 => Scalar.label
  have he : EqOn (Gaussian.density p i) (fun _ => 0) (clear 2) := by
    refine TensorOS.recover (clear_open _) (fun _ h => h)
      ((Gaussian.full p).moderate i).continuous continuousOn_const ?_
    intro f hc hs
    rw [← (Gaussian.full p).pair]
    simpa only [zero_mul,integral_zero] using! h ⟨f.val,hc,hs⟩
  let x : Events 2 := ![0,TensorOS.time 1]
  have hx : Injective x := by
    intro j k hjk
    have ht := congrFun hjk 0
    fin_cases j <;> fin_cases k <;> simp [x,TensorOS.time] at ht ⊢
  have hv := he (show x ∈ clear 2 from hx)
  change ((Gaussian.moment (Gaussian.array x)^p : ℝ) : ℂ) = 0 at hv
  simp [Gaussian.two_sites,x,Gaussian.covariance,Gaussian.radiusSq,TensorOS.time] at hv

end Lift

#print axioms Lift.model_gram
#print axioms Lift.model_positive
#print axioms Lift.base_star
#print axioms Lift.base_nonzero

end AperantonAudit
