module

public import LiftData

@[expose] public section

/-!
# Unit, permutation and shell estimates after adjoining zero channels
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

def weight (C : FullChannelIdx4D → ℝ) (p : FullChannelIdx4D → ℕ)
    (i : Fin n → FullChannelIdx4D) (δ : ℝ) :=
  (∏ j, C (i j)) * (n.factorial : ℝ)^2 * (1 + δ ^ (-(∑ j, (p (i j) : ℤ))))

lemma weight_nonneg {C : FullChannelIdx4D → ℝ} (p : FullChannelIdx4D → ℕ) (hc : ∀ i, 1 ≤ C i)
    (i : Fin n → FullChannelIdx4D) {δ : ℝ} (hd : 0 < δ) : 0 ≤ weight C p i δ := by
  have hm : 0 ≤ ∏ j, C (i j) := Finset.prod_nonneg fun _ _ => zero_le_one.trans (hc _)
  unfold weight
  positivity

def Estimate (N : Family) (C : FullChannelIdx4D → ℝ) (p : FullChannelIdx4D → ℕ) :=
    ∀ n (i : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
    ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.val x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖N n i F‖ ≤ weight C p i δ * ∫ x, ‖F.val x‖

lemma expansion (Y : Data) (i : Fin n → FullChannelIdx4D) (k : Fin n)
    (F : OffDiagSchwartzSubmodule n) :
    fill Y n i F = ∑ u ∈ (expand (i k)).support, ((expand (i k) u : ℝ) : ℂ) *
      fill Y n (Function.update i k (basis u)) F := by
  classical
  cases e : i k with
  | inl a =>
    have he : basis (label.symm a) = i k := by
      rw [e]
      exact congrArg embedTag4D (label.apply_symm_apply a)
    simp [expand,he]
  | inr a =>
    have hz : ¬ Kept i := by
      intro h
      have he := h k
      rw [e] at he
      contradiction
    simp [expand,fill_zero Y hz]


variable {Y : Data} (h : Common Y)

include h

lemma fill_unit (i : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0) :
    fill Y 0 i F = F.val 0 := by
  obtain ⟨a,rfl⟩ := (kept_eq i).mp (fun k => Fin.elim0 k)
  rw [fill_read,← spread_read]
  exact h.unit _ _

lemma fill_real (i : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n)
    (hF : ∀ x, (F.val x).im = 0) : (fill Y n i F).im = 0 := by
  by_cases hi : Kept i
  · obtain ⟨a,rfl⟩ := (kept_eq i).mp hi
    rw [fill_read]
    exact h.real a _ hF
  simp [fill_zero Y hi]

omit h in
lemma fill_time (h : Conditions Y) : Covariance (fill Y) theta := by
  intro n i F
  by_cases hi : Kept i
  · obtain ⟨a,rfl⟩ := (kept_eq i).mp hi
    rw [fill_read,fill_read]
    exact h.time a _ _ (time_apply F)
  simp [fill_zero Y hi]

lemma fill_shift (i : Fin n → FullChannelIdx4D) (v : Spacetime4) (F : OffDiagSchwartzSubmodule n) :
    fill Y n i (offDiagShiftN n v F) = fill Y n i F := by
  by_cases hi : Kept i
  · obtain ⟨a,rfl⟩ := (kept_eq i).mp hi
    rw [fill_read,fill_read,← spread_read,← spread_read]
    symm
    apply h.euclidean.translation _ (-v)
    intro x
    change F.val (x - fun _ => v) = F.val (fun k => x k + -v)
    simp [sub_eq_add_neg]
    rfl
  simp [fill_zero Y hi]

lemma fill_perm (i : Fin n → FullChannelIdx4D) (τ : Equiv.Perm (Fin n))
    (F : OffDiagSchwartzSubmodule n) :
    fill Y n (i ∘ τ.symm) (offDiagPermN n τ F) = fill Y n i F := by
  by_cases hi : Kept i
  · obtain ⟨a,rfl⟩ := (kept_eq i).mp hi
    rw [Function.comp_assoc,fill_read,fill_read,← spread_read,← spread_read]
    exact h.euclidean.symmetry (readTag ∘ a) τ.symm _ _ (fun _ => rfl)
  have hj : ¬ Kept (i ∘ τ.symm) := by
    intro ha
    exact hi (fun k => by simpa using ha (τ k))
  simp [fill_zero Y hi,fill_zero Y hj]

theorem estimate :
    ∃ (C : FullChannelIdx4D → ℝ) (p : FullChannelIdx4D → ℕ),
      (∀ j, 1 ≤ C j) ∧ Estimate (fill Y) C p := by
  obtain ⟨C,p,hC,hg⟩ := h.shell
  have hc : ∀ j, 1 ≤ (C ∘ forget) j := fun _ => hC _
  refine ⟨C ∘ forget,p ∘ forget,hc,?_⟩
  intro n i δ hd F hF
  by_cases hn : n = 0
  · subst n
    rw [fill_unit h,Measure.volume_pi_eq_dirac (x := (0 : SpacetimeN 0)),integral_dirac]
    simp [weight]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  by_cases hi : Kept i
  · obtain ⟨a,rfl⟩ := (kept_eq i).mp hi
    rw [fill_read,weight,← Nat.cast_sum,_root_.zpow_neg,zpow_natCast,← inv_pow]
    exact hg (Nat.pos_of_ne_zero hn) a hd ((convertTest n).symm F) (fun x h => hF x h)
  rw [fill_zero Y hi,LinearMap.zero_apply,norm_zero]
  exact mul_nonneg (weight_nonneg _ hc i hd) (integral_nonneg fun _ => norm_nonneg _)

end Lift

#print axioms Lift.expansion
#print axioms Lift.fill_time
#print axioms Lift.fill_perm
#print axioms Lift.estimate

end AperantonAudit
