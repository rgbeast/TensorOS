module

public import AllCut

@[expose] public section

/-!
# A channel with ambiguous parity is invisible in every projected word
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
open Aperanton.ContinuumO4Restoration4D
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
open TensorOS.Cartesian
namespace AllSectors

variable {N : Lift.Family} {Z : Lift.ScalarPart} {η : FullChannelIdx4D → ℝ}
  (C : MCTensorSO4System Z N η)
  (e : project M θ = project N η)

lemma zero_regular : Scan.Regular (0 : CoreForm n) := by
  refine ⟨fun _ => 0,fun _ _ => analyticAt_const,fun _ => ?_⟩
  simp

include A C e

theorem first_null (a : Fin (n+1) → FullChannelIdx4D) (p : θ (a 0) ≠ η (a 0)) :
    project M θ _ a = 0 := by
  have h : coreForms (project M θ) (n+1) a = 0 := by
    apply Scan.form_ext (regular A a) zero_regular (origin _)
    intro s
    obtain ⟨b⟩ := cut_exists s
    have h := b.read (canonical A) a
    have g := b.read (canonical C) a
    rw [projected_pair A,(kernel_iff A C).mpr e,e] at h
    rw [projected_pair C] at g
    rw [e]
    exact (mul_eq_mul_right_iff.mp (h.symm.trans g)).resolve_left
      (fun q => p (Complex.ofReal_injective q))
  exact LinearMap.ext fun f => congrArg (fun L : CoreForm (n+1) => L ((convertTest _).symm f)) h

theorem invisible (a : Fin n → FullChannelIdx4D) (j : Fin n) (p : θ (a j) ≠ η (a j)) :
    project M θ _ a = 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let σ := Equiv.swap (0 : Fin (n+1)) j
    have q : θ ((a ∘ σ.symm) 0) ≠ η ((a ∘ σ.symm) 0) := by simpa [σ] using p
    have h := first_null A C e _ q
    exact LinearMap.ext fun f => (permute A a σ f).symm.trans
      (congrArg (fun L => L (offDiagPermN _ σ f)) h)

theorem phase_independent (a : Fin n → FullChannelIdx4D) (f : OffDiagSchwartzSubmodule n) :
    weight θ a * project M θ n a f = weight η a * project N η n a f := by
  by_cases h : ∀ j, θ (a j) = η (a j)
  · have hw : weight θ a = weight η a := by
      apply Finset.prod_congr rfl
      intro k _
      have hk := h k
      cases ht : a k with
      | inl t => rfl
      | inr t =>
        rw [ht] at hk
        simp only [fullWickPhase4D,canonicalWickPhaseInr,hk]
    rw [e,hw]
  push Not at h
  obtain ⟨j,hj⟩ := h
  rw [← e,invisible A C e a j hj,LinearMap.zero_apply,mul_zero,mul_zero]

end AllSectors

#print axioms AllSectors.first_null
#print axioms AllSectors.invisible
#print axioms AllSectors.phase_independent

end AperantonAudit
