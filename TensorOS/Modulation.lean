module

public import TensorOS.Differences
public import TensorOS.ReflectedBounds
public import TensorWightman.Carriers

@[expose] public section

/-!
# Modulated envelopes as arbitrary joint positive-time packets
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
open scoped ContDiff
namespace Oscillation
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s m k N M : ℕ}
  {α β γ R B C D L h : ℝ}

def Pure {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (ξ : X →L[ℝ] ℂ) :=
  ∀ x, (ξ x).re = 0

lemma Pure.cap {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ξ : X →L[ℝ] ℂ}
    (hq : Pure ξ) (N : ℕ) : Cap (fun x => Complex.exp (ξ x)) 1 ‖ξ‖ N := by
  intro j _ x
  simpa only [Complex.norm_exp,hq x,Real.exp_zero] using Residual.exp_jet ξ x j

def advance (n : ℕ) (h : ℝ) : Events n := fun _ => time h

lemma advance_norm (n : ℕ) (hh : 0 ≤ h) : ‖advance n h‖ ≤ h :=
  (pi_norm_le_iff_of_nonneg hh).mpr fun _ => (time_norm h).trans_eq (abs_of_nonneg hh)

lemma advance_add (n : ℕ) (h t : ℝ) :
    advance n (h+t) = advance n h + advance n t :=
  funext fun _ => time_add _ _

structure Source (r : Tag → ℕ) (n : ℕ) where
  labels : Fin n → Index r
  f : Events n → ℂ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  support : tsupport f ⊆ positiveTimes n
  ξ : Events n →L[ℝ] ℂ
  pure : Pure ξ

namespace Source
variable (b : Source r n)

def signal (h : ℝ) (j : ℕ) (x : Events n) :=
  Complex.exp (b.ξ x) * envelope (advance n h) b.f j x

lemma signal_smooth (h : ℝ) (j : ℕ) : ContDiff ℝ ∞ (b.signal h j) :=
  b.ξ.contDiff.cexp.mul (Oscillation.smooth b.smooth _ _)

lemma signal_compact (h : ℝ) (j : ℕ) : HasCompactSupport (b.signal h j) :=
  (Oscillation.compact b.compact (advance n h) j).mul_left

lemma signal_support {x : Events n} {j : ℕ} (hx : x ∈ tsupport (b.signal h j)) :
    ∃ k : ℕ, k ≤ j ∧ x - k • advance n h ∈ tsupport b.f :=
  Oscillation.support (tsupport_mul_subset_right
    (f := fun x => Complex.exp (b.ξ x)) (g := envelope (advance n h) b.f j) hx)

lemma positive (hh : 0 ≤ h) (j : ℕ) : tsupport (b.signal h j) ⊆ positiveTimes n := by
  intro x hx
  obtain ⟨k,_,hk⟩ := b.signal_support hx
  apply positive_shift (a := k • time h) _ (b.support hk)
  simp only [Pi.smul_apply,time_time,nsmul_eq_mul]
  positivity

def packet (hh : 0 ≤ h) (j : ℕ) : Packet r :=
  ⟨n,b.labels,(b.signal_compact h j).toSchwartzMap (b.signal_smooth h j), b.positive hh j⟩

lemma signal_radius (hh : 0 ≤ h) {j : ℕ} (hj : j ≤ M) (hf : Radius b.f R) :
    Radius (b.signal h j) (R + M*h) := by
  intro x hx
  obtain ⟨k,hk,hs⟩ := b.signal_support hx
  have ht : ‖k • advance n h‖ ≤ M*h :=
    norm_nsmul_le.trans (mul_le_mul (Nat.cast_le.mpr (hk.trans hj))
      (advance_norm n hh) (norm_nonneg _) (Nat.cast_nonneg _))
  simpa only [sub_add_cancel] using (norm_add_le _ _).trans (add_le_add (hf _ hs) ht)

lemma signal_cap (hh : 0 ≤ h) (hl : 0 ≤ L) {j : ℕ} (hj : j ≤ M)
    (hf : Cap b.f B L (N+M)) (hd : L + ‖b.ξ‖ ≤ D) :
    Cap (b.signal h j) (B*(L*h)^j) D N := by
  have he := envelope_cap b.smooth j (N := N)
    (hf.weaken hl le_rfl le_rfl (Nat.add_le_add_left hj N)) (advance n h)
  have hm := (b.pure.cap N).mul b.ξ.contDiff.cexp (Oscillation.smooth b.smooth _ _) he
  rw [one_mul,add_comm ‖b.ξ‖] at hm
  have := hf.nonneg
  exact hm.weaken (by positivity) (by have := advance_norm n hh; gcongr) hd le_rfl

lemma step (flip : Complex.exp (b.ξ (advance n h)) = -1) (j : ℕ) (x : Events n) :
    b.signal h (j+1) x = -b.signal h j (x - advance n h) - b.signal h j x := by
  rw [signal,signal,signal,envelope_succ,diff,map_sub,Complex.exp_sub,flip]
  ring

end Source
end Oscillation

end TensorOS
