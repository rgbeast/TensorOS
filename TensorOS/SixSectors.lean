module

public import TensorOS.RotateLimit
public import TensorOS.CoordinatePlanes

@[expose] public section

/-!
# Six fixed rotations cover every large spatial translation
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
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}

abbrev Direction := Fin 3 × Bool

def angle (b : Bool) := if b then Real.pi / 4 else -(Real.pi / 4)

def plane (p : Direction) : Mat := Planes.turn p.1 (angle p.2)

lemma proper_plane (p : Direction) : Rotation (plane p) := Planes.proper _ _

lemma space_le (t : Point) (j : Fin 3) :
    |t j.succ| ≤ Cluster.margin (Last.pos (0,spacePart t)) := by
  let u := Last.pos (0,spacePart t)
  have he : (Last.spatial u) j = t j.succ := by fin_cases j <;> rfl
  change _ ≤ ‖Last.spatial u‖ - |(0:ℝ)|
  rw [abs_zero,sub_zero,← he,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

lemma rotation_size (x : Point) (hx : x 0 = 0) (j : Fin 3)
    (hm : ∀ k : Fin 3, |x k.succ| ≤ |x j.succ|) (b : Bool)
    (hb : b = decide (0 ≤ x j.succ)) :
    |x j.succ| ≤ 2*(plane (j,b) *ᵥ x) 0 ∧
    (plane (j,b) *ᵥ x) 0 = |(plane (j,b) *ᵥ x) j.succ| ∧
    ‖plane (j,b) *ᵥ x‖ ≤ 2*(plane (j,b) *ᵥ x) 0 := by
  let y := plane (j,b) *ᵥ x
  have ht : y 0 = Real.sqrt 2 / 2 * |x j.succ| := by
    change (Planes.turn j (angle b) *ᵥ x) 0 = _
    rw [Planes.first,hx,mul_zero,zero_add,hb]
    by_cases ha : 0 ≤ x j.succ
    · simp [angle,ha,Real.sin_pi_div_four,abs_of_nonneg ha]
    · simp [angle,ha,Real.sin_pi_div_four,abs_of_neg (not_le.mp ha)]
  have hs : |y j.succ| = y 0 := by
    rw [ht]
    change |(Planes.turn j (angle b) *ᵥ x) j.succ| = _
    rw [Planes.second,hx,mul_zero,sub_zero,abs_mul]
    cases b <;> simp [angle,Real.cos_pi_div_four] <;> left <;> positivity
  have he : |x j.succ| ≤ 2*y 0 := by
    rw [ht]
    have hh : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hh (abs_nonneg (x j.succ))]
  have hp : 0 ≤ y 0 := hs ▸ abs_nonneg _
  refine ⟨he,hs.symm,(pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two hp)).mpr fun k => ?_⟩
  change ‖y k‖ ≤ 2*y 0
  rw [Real.norm_eq_abs]
  cases k using Fin.cases with
  | zero => rw [abs_of_nonneg hp]; linarith
  | succ k =>
    by_cases hk : k = j
    · rw [hk,hs];linarith
    have hv : y k.succ = x k.succ := Planes.rest hk (angle b) x
    rw [hv]
    exact (hm k).trans he

theorem cover (x : Point) (hx : x 0 = 0) (R : ℝ)
    (hs : (4*R)^2 < spaceSq x) :
    ∃ p : Direction, ‖plane p *ᵥ x‖ ≤ 2*(plane p *ᵥ x) 0 ∧ R ≤ (plane p *ᵥ x) 0 ∧
      R ≤ Cluster.margin (Last.pos (0,spacePart (plane p *ᵥ x))) := by
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin 3 => |x j.succ|) Finset.univ_nonempty
  let p : Direction := (j,decide (0 ≤ x j.succ))
  obtain ⟨ha,hb,hc⟩ := rotation_size x hx j (fun k => hm k (Finset.mem_univ _)) p.2 rfl
  have hl : 2*R ≤ |x j.succ| := by
    have hh : spaceSq x ≤ ∑ _ : Fin 3, |x j.succ|^2 :=
      Finset.sum_le_sum fun i hi => by
        rw [← sq_abs (x i.succ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hm i hi) _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    apply le_of_sq_le_sq _ (abs_nonneg _)
    norm_num at hh
    rw [sq_abs]
    nlinarith [sq_nonneg R]
  have hu : R ≤ (plane p *ᵥ x) 0 := by change R ≤ (plane (j,p.2) *ᵥ x) 0;linarith
  exact ⟨p,hc,hu,hu.trans (hb.le.trans (space_le _ _))⟩

end Reverse

end TensorOS
