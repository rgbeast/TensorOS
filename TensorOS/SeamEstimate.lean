module

public import TensorOS.HalfPeriod

@[expose] public section

/-!
# Uniform frequency estimate for modulated positive-time blocks

The cost contains derivative losses up to order 2ns. The price of each
extra inverse frequency is independent of the modulation.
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

namespace Source
structure Control (b : Source r m) (Λ : Set (Index r)) (n N : ℕ) (R B L D : ℝ) : Prop where
  size : m ≤ n
  labels : ∀ j, b.labels j ∈ Λ
  radius : Radius b.f R
  cap : Cap b.f B L N
  modulation : L + ‖b.ξ‖ ≤ D

variable {b : Source r m}

lemma Control.bound (hb : b.Control Λ n (2*n*s+M) R B L D)
    (g : WindowGrowth S Λ (2*n) s α β γ) (unit : Normalized S)
    (hn : 0 < n) (hr : 0 ≤ R) (hl : 1 ≤ L) (hh : 0 ≤ h) (hu : M*h ≤ 1)
    {j : ℕ} (hj : j ≤ M) :
    reflectionNorm S (b.packet hh j) ≤
      (B * cost α β γ (R+1) (2*D) s (2*n) ^ n) * (L*h)^j := by
  have hr' : 1 ≤ R+1 := by linarith
  have hd : 1 ≤ D := hl.trans ((le_add_of_nonneg_right (norm_nonneg b.ξ)).trans hb.modulation)
  have ht : Radius (b.packet hh j).test (R+1) :=
    fun x hx => (b.signal_radius hh hj hb.radius _ hx).trans (by linarith)
  rw [mul_right_comm]
  exact g.packet_bound unit hn _ hb.size hb.labels ht
    (b.signal_cap hh (by positivity) hj hb.cap hb.modulation) hr' hd

lemma Control.initial (hb : b.Control Λ n (2*n*s+M) R B L D)
    (g : WindowGrowth S Λ (2*n) s α β γ) (unit : Normalized S)
    (hn : 0 < n) (hr : 0 ≤ R) (hl : 1 ≤ L) :
    reflectionNorm S b.base ≤ B * cost α β γ (R+1) (2*D) s (2*n) ^ n := by
  simpa only [pow_zero,mul_one,packet_zero] using hb.bound g unit hn hr hl (le_refl 0)
    (by simp) (Nat.zero_le M)

end Source

theorem seam (g : WindowGrowth S Λ (2*n) s α β γ) (unit : Normalized S)
    (et : E1a S) (e : E2 S) (hn : 0 < n) (hr : 0 ≤ R) (hl : 1 ≤ L)
    (hm : 0 < M) (hd : 0 < d) (ht : M*d < τ)
    {a : Source r k} {b : Source r m}
    (ha : a.Control Λ n (2*n*s+M) R B L D) (hb : b.Control Λ n (2*n*s+M) R C L D) :
    ‖gap S a.base b.base τ‖ * (1+b.frequency)^M ≤
      B*C * cost α β γ (R+1) (2*D) s (2*n) ^ (2*n) * price L d M ^ M := by
  have h₁ := ha.initial g unit hn hr hl
  have h₂ := hb.initial g unit hn hr hl
  have ha0 : 0 ≤ reflectionNorm S a.base := Real.sqrt_nonneg _
  have hb0 : 0 ≤ reflectionNorm S b.base := Real.sqrt_nonneg _
  have hb1 := hb0.trans h₂
  have hf : 0 ≤ b.frequency := abs_nonneg _
  have ht' : 0 < τ := lt_trans (by positivity) ht
  let K := cost α β γ (R+1) (2*D) s (2*n) ^ n
  have he : B*C * cost α β γ (R+1) (2*D) s (2*n) ^ (2*n) = (B*K)*(C*K) := by
    rw [Nat.mul_comm 2 n,pow_mul,sq]; unfold K; ac_rfl
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ hb1) (pow_nonneg (price_pos hl hd M).le M))
  by_cases hw : b.frequency ≤ M*π
  · have hg := e.one_gap et a.base b.base
    rw [← hg.2.1 _ ht']
    exact mul_le_mul ((hg.2.2 τ ht').trans (mul_le_mul_of_nonneg_left h₂ ha0))
      (pow_le_pow_left₀ (by positivity) (price_low hl hd hw) _) (by positivity)
      (mul_nonneg ha0 hb1)
  obtain ⟨h,hh,hu,hk,hp,flip⟩ := b.half_period hm (lt_of_not_ge hw)
  have hg := b.decay a.base hh e et flip
    (fun _ hj => hb.bound g unit hn hr hl hh hk hj) hd ht
  rw [b.packet_zero] at hg
  apply (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (1+b.frequency)^M)).trans
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (price_high hl hd hh hu hp) _)
    (mul_nonneg ha0 hb1)

end Oscillation

end TensorOS
