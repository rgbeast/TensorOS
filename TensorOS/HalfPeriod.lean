module

public import TensorOS.GapDecay

@[expose] public section

/-!
# A polynomial price for a half-period and a Cauchy margin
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
namespace Oscillation
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s m k N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {d τ : ℝ}

def price (L d : ℝ) (M : ℕ) := (π+1)*((M:ℝ)+L+d⁻¹)

lemma price_pos (hl : 1 ≤ L) (hd : 0 < d) (M : ℕ) : 0 < price L d M := by
  unfold price; positivity

lemma price_low (hl : 1 ≤ L) (hd : 0 < d) {w : ℝ} (hw : w ≤ M*π) :
    1+w ≤ price L d M := by
  unfold price
  have := Real.pi_pos
  have := inv_pos.mpr hd
  nlinarith

lemma price_high (hl : 1 ≤ L) (hd : 0 < d) {w : ℝ} (_hh : 0 ≤ h) (hu : h ≤ 1)
    (he : h*w = π) : (L*h+h/d)*(1+w) ≤ price L d M := by
  rw [show (L*h+h/d)*(1+w) = (h+h*w)*(L+d⁻¹) by rw [div_eq_mul_inv];ring,he]
  unfold price
  gcongr ?_ * ?_ <;> linarith

lemma flip_of_frequency {x : ℂ} (hp : x.re = 0) (he : h*|x.im| = π) :
    Complex.exp (h • x) = -1 := by
  have hx : x = (x.im:ℂ) * Complex.I := by apply Complex.ext <;> simp [hp]
  rw [hx,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul]
  by_cases hs : 0 ≤ x.im
  · rw [abs_of_nonneg hs] at he
    rw [he,Complex.exp_pi_mul_I]
  rw [abs_of_neg (lt_of_not_ge hs),mul_neg] at he
  rw [show h*x.im = -π by linarith,Complex.ofReal_neg,neg_mul,Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

namespace Source
variable (b : Source r m)

def frequency := |(b.ξ (advance m 1)).im|

lemma half_period (hm : 0 < M) (hb : M * π < b.frequency) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ M*h ≤ 1 ∧ h*b.frequency = π ∧
      Complex.exp (b.ξ (advance m h)) = -1 := by
  let h := π/b.frequency
  have hw : 0 < b.frequency := lt_trans (by positivity) hb
  have hh : 0 ≤ h := by unfold h;positivity
  have hu : M*h ≤ 1 := by
    rw [show M*h = M*π/b.frequency by unfold h;ring,div_le_iff₀ hw,one_mul]; exact hb.le
  have he : h*b.frequency = π := div_mul_cancel₀ _ hw.ne'
  refine ⟨h,hh,(le_mul_of_one_le_left hh (by exact_mod_cast hm : (1:ℝ) ≤ M)).trans hu,hu,he,?_⟩
  have ha : advance m h = h • advance m 1 := by
    funext i
    change time h = h • time 1
    rw [← time_mul,mul_one]
  rw [ha,map_smul]
  exact flip_of_frequency (b.pure _) he

def base := b.packet (le_refl (0:ℝ)) 0

lemma packet_zero (hh : 0 ≤ h) : b.packet hh 0 = b.base := by
  unfold base packet
  congr 1

end Source
end Oscillation

end TensorOS
