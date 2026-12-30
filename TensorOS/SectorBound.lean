module

public import TensorOS.BlockGeometry

@[expose] public section

/-!
# One polynomial majorant for all translated sectors

Near the origin the sector controls the norm of the translation itself.
Far away, reflection positivity replaces the translated word by two
diagonal words of controlled size. The powers may depend on the labels.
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : SectorData r)
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}

lemma enlarge {F : Events n → ℂ} {N K : ℕ} {D C R : ℝ} (he : Estimate F D K)
    (hD : 0 ≤ D) (hc : D ≤ C) (hk : K ≤ N) (hx : Spacing x δ)
    (hr : 1 + ‖x‖ ≤ 5 * (1 + R)) :
    ‖F x‖ ≤ C * 5^N * ((1 + R) / δ)^N := by
  have hδ := hx.pos
  have ha : 1 ≤ (1 + ‖x‖)/δ := (one_le_div hδ).mpr
    (hx.le_one.trans (le_add_of_nonneg_right (norm_nonneg _)))
  rw [mul_assoc,← mul_pow,← mul_div_assoc]
  apply (he _ _ hx).trans
  refine mul_le_mul hc ?_ (by positivity) (hD.trans hc)
  exact (pow_le_pow_right₀ ha hk).trans
    (pow_le_pow_left₀ (zero_le_one.trans ha) (div_le_div_of_nonneg_right hr hδ.le) _)

theorem sector_bound (i : Fin n → Index r) (j : Fin m → Index r) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (x : Events n) (y : Events m) (t : Point) (δ : ℝ),
      apartTimes x → apartTimes y → ‖t‖ ≤ 2*t 0 → Spacing (slide x y t) δ →
      ‖h.point (Fin.append i j) (slide x y t)‖ ≤ C * ((1 + ‖Fin.append x y‖) / δ)^N := by
  obtain ⟨D,K,hD,hd⟩ := (h.full.moderate (Fin.append i j)).bound
  obtain ⟨D₁,K₁,hD₁,hd₁⟩ := (h.full.moderate (Fin.append i i)).bound
  obtain ⟨D₂,K₂,hD₂,hd₂⟩ := (h.full.moderate (Fin.append j j)).bound
  let C := D+D₁+D₂
  let N := K+K₁+K₂
  refine ⟨C*5^N,N,by unfold C; positivity,?_⟩
  intro x y t δ hx hy hc hz
  rcases le_total (t 0) (height x + height y) with ht|ht
  · exact enlarge hd hD (by unfold C; linarith) (by unfold N; omega) hz (near_norm x y t hc ht)
  have ⟨h₁,h₂⟩ := blocks_spacing hz
  have ⟨ha,hb⟩ := blocks_norm x y
  let R := ‖Fin.append x y‖
  let M := C * 5^N * ((1 + R) / δ)^N
  have e₁ : ‖h.pstate (raised i (apart_reflect hx))‖^2 ≤ M := by
    rw [raised_square]
    apply enlarge hd₁ hD₁ (by unfold C; linarith) (by unfold N; omega)
      (double_spacing (reflect_spacing h₁))
    have he := double_norm (theta x)
    rw [theta_norm] at he
    unfold R
    linarith [norm_nonneg x]
  have e₂ : ‖h.pstate (raised j hy)‖^2 ≤ M := by
    rw [raised_square]
    apply enlarge hd₂ hD₂ (by unfold C; linarith) (by unfold N; omega) (double_spacing h₂)
    unfold R
    linarith [double_norm y,norm_nonneg y]
  apply (point_estimate h i j hx hy t ht).trans
  nlinarith only [e₁,e₂,sq_nonneg (‖h.pstate (raised i (apart_reflect hx))‖ - ‖h.pstate (raised j hy)‖)]

end Reverse

end TensorOS
