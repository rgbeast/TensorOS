module

public import TensorOS.Windows

@[expose] public section

/-!
# Finite differences of a compact smooth envelope

Each difference consumes one derivative and gains the norm of the
translation. Its support lies in a finite union of forward translates.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
open scoped ContDiff
namespace Oscillation
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → ℂ} {B L : ℝ} {N : ℕ}

def diff (v : X) (f : X → ℂ) (x : X) := f (x-v) - f x

def envelope (v : X) (f : X → ℂ) : ℕ → X → ℂ :=
  Nat.rec (motive := fun _ => X → ℂ) f (fun _ g => diff v g)

omit [NormedSpace ℝ X] in
lemma envelope_succ (v : X) (f : X → ℂ) (j : ℕ) :
    envelope v f (j+1) = diff v (envelope v f j) := rfl

lemma diff_smooth (hf : ContDiff ℝ ∞ f) (v : X) : ContDiff ℝ ∞ (diff v f) :=
  (hf.comp (contDiff_id.sub contDiff_const)).sub hf

omit [NormedSpace ℝ X] in
lemma diff_compact (hf : HasCompactSupport f) (v : X) : HasCompactSupport (diff v f) := by
  have ht : HasCompactSupport (fun x => f (x-v)) := by
    simpa only [sub_eq_add_neg,comp_def] using! hf.comp_homeomorph (Homeomorph.addRight (-v))
  exact ht.sub hf

lemma smooth (hf : ContDiff ℝ ∞ f) (v : X) (j : ℕ) : ContDiff ℝ ∞ (envelope v f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact diff_smooth ih _

omit [NormedSpace ℝ X] in
lemma compact (hf : HasCompactSupport f) (v : X) (j : ℕ) :
    HasCompactSupport (envelope v f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact diff_compact ih _

omit [NormedSpace ℝ X] in
lemma support {v x : X} {j : ℕ} (hx : x ∈ tsupport (envelope v f j)) :
    ∃ k : ℕ, k ≤ j ∧ x - k • v ∈ tsupport f := by
  induction j generalizing x with
  | zero => exact ⟨0,le_rfl,by simpa [envelope] using hx⟩
  | succ j ih =>
    rcases tsupport_sub (fun y => envelope v f j (y-v)) (envelope v f j) hx with h|h
    · obtain ⟨k,hk,hs⟩ := ih (tsupport_comp_subset_preimage (envelope v f j)
        (continuous_id.sub (continuous_const (y := v))) h)
      refine ⟨k+1,Nat.succ_le_succ hk,?_⟩
      change (x-v)-k • v ∈ tsupport f at hs
      rw [add_smul,one_smul,add_comm,← sub_sub]; exact hs
    · obtain ⟨k,hk,hs⟩ := ih h
      exact ⟨k,by omega,hs⟩

lemma diff_cap (hf : ContDiff ℝ ∞ f) (hc : Cap f B L (N+1)) (v : X) :
    Cap (diff v f) (B*(L*‖v‖)) L N := by
  intro j hj x
  have hd : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
  have hb (y : X) (_ : y ∈ (Set.univ : Set X)) :
      ‖fderiv ℝ (iteratedFDeriv ℝ j f) y‖ ≤ B*L^(j+1) := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hc _ (Nat.succ_le_succ hj) _
  have he := (convex_univ (𝕜 := ℝ) (E := X)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) hb (Set.mem_univ x) (Set.mem_univ (x-v))
  have hs : ContDiff ℝ j (fun x => f (x-v)) :=
    (hf.of_le (mod_cast le_top)).comp (contDiff_id.sub contDiff_const)
  change ‖iteratedFDeriv ℝ j ((fun z => f (z-v)) - f) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply hs.contDiffAt (hf.of_le (mod_cast le_top)).contDiffAt,
    iteratedFDeriv_comp_sub]
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at he
  exact he.trans_eq (by rw [pow_succ]; ring)

lemma envelope_cap (hf : ContDiff ℝ ∞ f) (j : ℕ) (hc : Cap f B L (N+j)) (v : X) :
    Cap (envelope v f j) (B*(L*‖v‖)^j) L N := by
  induction j generalizing N with
  | zero => simpa [envelope] using hc
  | succ j ih =>
    have hi := ih (N := N+1) (by rw [show N+1+j = N+(j+1) by omega];exact hc)
    rw [envelope_succ,pow_succ,← mul_assoc]
    exact diff_cap (smooth hf v j) hi v

end Oscillation

end TensorOS
