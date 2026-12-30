module

public import TensorOS.CoordinateJets

@[expose] public section

/-!
# The OS II seminorm in event coordinates

The flattening uses finProdFinEquiv so the rank-zero specialization
agrees definitionally with the upstream d = 3 interface.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS
namespace Coordinates
variable {n k b s : ℕ}

/-- Each time index comes before the three spatial indices. -/
def flatLinear (n : ℕ) : Events n ≃ₗ[ℝ] (Fin (n*4) → ℝ) :=
  LinearEquiv.trans
    ({(Equiv.curry (Fin n) (Fin 4) ℝ).symm with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl} : Events n ≃ₗ[ℝ] (Fin n × Fin 4 → ℝ))
    (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm)

def flatten (n : ℕ) := (flatLinear n).toContinuousLinearEquiv

def isometry (n : ℕ) : Events n ≃ₗᵢ[ℝ] (Fin (n*4) → ℝ) where
  toLinearEquiv := flatLinear n
  norm_map' := by
    intro x
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      let j : Fin n × Fin 4 := finProdFinEquiv.symm i
      exact (norm_le_pi_norm (x j.1) j.2).trans (norm_le_pi_norm x j.1)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      have hh := norm_le_pi_norm (flatLinear n x) (finProdFinEquiv (i,j))
      change ‖x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2‖ ≤ _ at hh
      rwa [Equiv.symm_apply_apply] at hh

def read (f : Test n) : SchwartzMap (Fin (n*4) → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flatten n).symm f

lemma derivative (f : Test n) (x : Fin (n*4) → ℝ) (b : ℕ) :
    ‖iteratedFDeriv ℝ b (read f) x‖ = ‖iteratedFDeriv ℝ b f ((isometry n).symm x)‖ :=
  (isometry n).symm.norm_iteratedFDeriv_comp_right f x b

def original (n r : ℕ) (f : Test n) := size r (read f)

lemma axis_control (hk : k ≤ n*s) (hb : b ≤ n*s) (f : Test n) (x : Fin (n*4) → ℝ) :
    ‖x‖^k * ‖iteratedFDeriv ℝ b (read f) x‖ ≤ aritySeminorm n s f := by
  rw [derivative]
  have hu := SchwartzMap.le_seminorm ℝ k b f ((isometry n).symm x)
  rw [LinearIsometryEquiv.norm_map] at hu
  apply hu.trans
  exact (Finset.le_sup (f := schwartzSeminormFamily ℝ (Events n) ℂ)
    (s := Finset.Iic (n*s,n*s)) (Finset.mem_Iic.mpr (show (k,b) ≤ _ from ⟨hk,hb⟩))) f

def loss (n s : ℕ) : ℝ := ((↑(n*4:ℕ) : ℝ)+1)^(n*s)

lemma loss_nonneg (n s : ℕ) : 0 ≤ loss n s := by unfold loss; positivity

lemma upper (f : Test n) (s : ℕ) :
    loss n s * aritySeminorm n s f ∈ upperBounds (values (n*s) (read f)) := by
  rintro _ ⟨x,b,hb,c,rfl⟩
  have hw : 0 ≤ weight x := zero_le_one.trans (weight_one x)
  apply (mul_le_mul (pow_le_pow_left₀ hw (weight_upper x) (n*s))
    (axis_le (iteratedFDeriv ℝ b (read f) x) c) (norm_nonneg _) (by positivity)).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖x‖ 1 with h|h
  · rw [max_eq_left h,one_pow]
    simpa only [pow_zero] using axis_control (Nat.zero_le _) hb f x
  · rw [max_eq_right h]
    exact axis_control le_rfl hb f x

lemma empty_jet (f : Test n) (s : ℕ) :
    value (n*s) (read f) 0 0 Fin.elim0 ∈ values (n*s) (read f) :=
  ⟨0,0,Nat.zero_le _,Fin.elim0,rfl⟩

theorem original_le (f : Test n) (s : ℕ) :
    original n (n*s) f ≤ loss n s * aritySeminorm n s f :=
  csSup_le ⟨_,empty_jet f s⟩ (upper f s)

lemma original_nonneg (f : Test n) (s : ℕ) : 0 ≤ original n (n*s) f := by
  apply le_trans _ (le_csSup ⟨_,upper f s⟩ (empty_jet f s))
  unfold value weight
  positivity

theorem le_original (f : Test n) (s : ℕ) :
    aritySeminorm n s f ≤ loss n s * original n (n*s) f := by
  have ho := original_nonneg f s
  apply Seminorm.finset_sup_apply_le (mul_nonneg (loss_nonneg _ _) ho)
  rintro ⟨k,b⟩ h
  obtain ⟨hk,hb⟩ : k ≤ n*s ∧ b ≤ n*s := Finset.mem_Iic.mp h
  apply SchwartzMap.seminorm_le_bound ℝ _ _ _ (mul_nonneg (loss_nonneg _ _) ho)
  intro y
  obtain ⟨x,rfl⟩ := (isometry n).symm.surjective y
  rw [← derivative,LinearIsometryEquiv.norm_map]
  have hw : ‖x‖^k ≤ weight x^(n*s) :=
    (pow_le_pow_left₀ (norm_nonneg _) (weight_lower x) k).trans
      (pow_le_pow_right₀ (weight_one x) hk)
  have hm : ((↑(n*4:ℕ) : ℝ))^b ≤ loss n s := by
    unfold loss
    exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (by simp) hb)
  have hh : 0 ≤ weight x := zero_le_one.trans (weight_one x)
  apply (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
  rw [← Real.norm_of_nonneg (pow_nonneg hh _),← norm_smul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hm ho)
  apply from_axes _ ho
  intro c
  rw [_root_.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact le_csSup ⟨_,upper f s⟩ ⟨x,b,hb,c,rfl⟩

end Coordinates

end TensorOS
