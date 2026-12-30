module

public import LiftGram

@[expose] public section

/-!
# Sharp attainability and the component reality test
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

def mixed : Fin 2 → Label := ![.scalar0pp,.pseudoscalar0mp]

theorem mixed_read (p : ℕ) (z : ℂ) (f : CoreTest 2) :
    model p z 2 mixed f = z * base p 2 f := by
  simp [model,mixed,atom,Fin.prod_univ_two]

theorem pure_read (p : ℕ) (z : ℂ) (f : CoreTest n) :
    model p z n (fun _ => .scalar0pp) f = base p n f := by
  simp [model,atom]

lemma domination (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) (a : Fin n → Label) (f : CoreTest n) :
    ‖model p z n a f‖ ≤ ‖base p n f‖ := by
  change ‖(∏ k, atom z (a k)) * base p n f‖ ≤ _
  rw [norm_mul,norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) fun k _ => ?_)
  cases a k <;> simp [atom,hz]

theorem controlled {p : ℕ} (hp : p ≤ 8) {Y : Data}
    (h : ∀ {n}, 0 < n → ∀ (a : Fin n → Label) (f : CoreTest n),
      ‖Y n a f‖ ≤ 3 * ‖base p n f‖) :
    Shell.Channels Y := by
  obtain ⟨C,q,hc,hg⟩ :=
    Shell.core_iff.mpr ((Gaussian.channel_iff p).mpr hp)
  refine ⟨fun _ => 3*C Scalar.label,fun _ => q Scalar.label,fun _ => by
    linarith [hc Scalar.label],?_⟩
  intro n hn a δ hd f hs
  apply (h hn a f).trans
  have h3 : (3:ℝ) ≤ 3^n := le_self_pow₀ (by norm_num) hn.ne'
  have h0 := hg hn (fun _ => Scalar.label) hd f hs
  apply (mul_le_mul h3 h0 (norm_nonneg _) (by positivity)).trans_eq
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]

theorem channels_iff (p : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Shell.Channels (model p z) ↔ p ≤ 8 := by
  constructor
  · rintro ⟨C,q,hc,hg⟩
    apply (Gaussian.channel_iff p).mp
    apply Shell.core_iff.mp
    refine ⟨fun _ => C .scalar0pp,fun _ => q .scalar0pp,fun _ => hc _,?_⟩
    intro n hn i δ hd f hs
    dsimp only
    rw [base_any,← pure_read p z]
    exact hg hn (fun _ => .scalar0pp) hd f hs
  intro hp
  refine controlled hp fun _ a f => (domination p hz a f).trans ?_
  exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

lemma common_phase {p : ℕ} {z : ℂ} (h : Common (model p z)) : conj z = z := by
  obtain ⟨f,hf⟩ := base_nonzero p
  obtain ⟨g,hg⟩ := star_core f
  have e := h.star mixed f g hg
  rw [mixed_read,mixed_read,base_star _ _ _ hg,map_mul] at e
  exact mul_right_cancel₀ (by simpa using hf : conj (base p 2 f) ≠ 0) e.symm

theorem real_model {p : ℕ} (hp : p ≤ 8) : Realized (model p 0) := by
  apply (intrinsic_iff _).mpr
  refine ⟨⟨model_unit p 0,model_euclidean p 0,
    (channels_iff p 0 (by simp)).mpr hp,?_⟩,model_positive _ (by simp)⟩
  intro n a f hf
  have e : conj (model p 0 n a f) = model p 0 n a f := by
    change conj ((∏ k, atom 0 (a k)) * base p n f) = _
    rw [map_mul,base_real p hf,map_prod]
    have h (k : Fin n) : conj (atom 0 (a k)) = atom 0 (a k) := by
      cases a k <;> simp [atom]
    simp only [h]
    rfl
  have hi := congrArg Complex.im e
  rw [Complex.conj_im] at hi
  linarith

/-- On this family the admission threshold is exactly eight. The necessity
already holds without time reflection. The sufficiency includes it. -/
theorem scalar_iff (p : ℕ) :
    (∃ (s : ScalarPart) (N : Family) (t : FullChannelIdx4D → ℝ),
      Nonempty (MCTensorSO4System s N t) ∧ Covariance N t ∧
        Agrees N (fun _ => embedTag4D .scalar0pp) (Gaussian.hierarchy p)) ↔ p ≤ 8 := by
  constructor
  · rintro ⟨s,N,t,⟨B⟩,_,e⟩
    exact (Gaussian.channel_iff p).mp (channel_shell B e)
  intro hp
  obtain ⟨s,N,t,u,ht,e⟩ := real_model hp
  refine ⟨s,N,t,u,ht,restrict_iff.mp ?_⟩
  funext n i
  apply LinearMap.ext
  intro f
  rw [base_any,← pure_read p 0,← e]
  rfl

lemma zero_mixed {p : ℕ} {w : ℂ} {Y : Data} (h : Realized Y)
    (hp : ∀ f : CoreTest 2, Y 2 (fun _ => .scalar0pp) f = base p 2 f)
    (hm : ∀ f : CoreTest 2, Y 2 mixed f = w * base p 2 f) : w = 0 := by
  obtain ⟨f,hf⟩ := base_nonzero p
  let g := (convertTest 2).symm (offDiagO4N 2 thetaMat4D (convertTest 2 f))
  have hg : ∀ x, g.val x = f.val (TensorOS.reflect ∘ x) := time_apply (convertTest 2 f)
  have hs := (necessary h).time (fun _ => .scalar0pp) f g hg
  simp only [hp,tagThetaSign4D,Finset.prod_const_one,Complex.ofReal_one,one_mul] at hs
  have ha := (necessary h).time mixed f g hg
  rw [hm,hm,hs] at ha
  simp [mixed,tagThetaSign4D,Fin.prod_univ_two] at ha
  have he : w * base p 2 f = 0 := by linear_combination ha / 2
  exact (mul_eq_zero.mp he).resolve_right hf

theorem model_iff (p : ℕ) (z : ℂ) :
    Realized (model p z) ↔ p ≤ 8 ∧ z = 0 := by
  constructor
  · intro h
    have hz := zero_mixed h (pure_read p z) (mixed_read p z)
    subst z
    exact ⟨(channels_iff p 0 (by simp)).mp (necessary h).shell,rfl⟩
  rintro ⟨h,rfl⟩
  exact real_model h

end Lift

#print axioms Lift.controlled
#print axioms Lift.channels_iff
#print axioms Lift.common_phase
#print axioms Lift.real_model

#print axioms Lift.scalar_iff
#print axioms Lift.model_iff

end AperantonAudit
