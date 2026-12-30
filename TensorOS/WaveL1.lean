module

public import TensorOS.WaveDecay
public import TensorWightman.TimeFirstFourier
public import TensorWightman.Fourier
public import TensorWightman.Translation
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# An integrable product majorant with explicit dimension dependence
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
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace
open Residual (waves waves_apply waves_re)
namespace Local
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}

abbrev Frequencies (n : ℕ) := JointVacuum.Flat n


lemma flat_volume (n : ℕ) : MeasurePreserving (flat n) :=
  (PiLp.volume_preserving_toLp (Fin n × Fin 4)).comp JointVacuum.uncurry_volume

lemma coordinate (v : Frequencies n) (i : Fin n × Fin 4) :
    |v i| ≤ ‖waves (flat n) v‖ := by
  let x := (flat n).symm (EuclideanSpace.single i 1)
  have hx : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro a
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro b
    change ‖EuclideanSpace.single i (1:ℝ) (a,b)‖ ≤ 1
    rw [PiLp.single_apply]; split <;> simp
  have he := (waves (flat n) v).le_of_opNorm_le le_rfl x
  have hb : ‖waves (flat n) v x‖ ≤ ‖waves (flat n) v‖ :=
    he.trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  rw [waves_apply,show flat n x = _ from (flat n).apply_symm_apply _,
    EuclideanSpace.inner_single_right] at hb
  simp only [starRingEnd_apply,star_trivial,one_mul,norm_mul,Complex.norm_real,Complex.norm_I,
    mul_one,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ) < 2),
    abs_of_pos Real.pi_pos] at hb
  exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ 2*π by linarith [Real.pi_gt_three])).trans hb

def major (v : Frequencies n) := ∏ i, (1 + (v i)^2)⁻¹

theorem major_integrable (n : ℕ) : Integrable (@major n) := by
  have h : Integrable (fun x : Fin n × Fin 4 → ℝ => ∏ i, (1+(x i)^2)⁻¹) :=
    Integrable.fintype_prod (μ := fun _ => volume)
      (f := fun _ t => (1+t^2)⁻¹) (fun _ => integrable_inv_one_add_sq)
  exact (PiLp.volume_preserving_ofLp (Fin n × Fin 4)).integrable_comp_of_integrable h

theorem major_integral (n : ℕ) : (∫ v : Frequencies n, major v) = (π^4)^n := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 4 => ℝ)
  have he : MeasurePreserving e := PiLp.volume_preserving_ofLp _
  have h := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun x => ∏ i, (1+(x i)^2)⁻¹)
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => (1+t^2)⁻¹),
    integral_univ_inv_one_add_sq,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.mul_comm,pow_mul] at h
  exact h

lemma weighted_le {z : ℂ} {v : Frequencies n}
    (hz : ‖z‖ * (1+‖waves (flat n) v‖)^(8*n) ≤ B) : ‖z‖ ≤ B * major v := by
  rw [major,Finset.prod_inv_distrib,← div_eq_mul_inv,le_div_iff₀
    (Finset.prod_pos fun _ _ => by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hz
  calc
    _ ≤ ∏ _ : Fin n × Fin 4, (1+‖waves (flat n) v‖)^2 := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      have he := pow_le_pow_left₀ (abs_nonneg _) (coordinate v i) 2
      rw [sq_abs] at he
      nlinarith [norm_nonneg (waves (flat n) v)]
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_fin,← pow_mul,show 2*(n*4) = 8*n by omega]

end Local

end TensorOS
