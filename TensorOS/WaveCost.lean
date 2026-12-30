module

public import TensorOS.WaveTransport

@[expose] public section

/-!
# Separating the frequency losses from the reflection constants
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
namespace Local
open TensorOS.Oscillation
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {V : ℝ} {p : ℕ}

def steps (s n : ℕ) := (2*s+8)*n
def margin (w : ℝ) (M : ℕ) := w / ((M:ℝ)+1)
def stretch (w R : ℝ) (n : ℕ) := 1 + 16*n*(slope w R)⁻¹

def coefficient (α β γ w R : ℝ) (s p n : ℕ) :=
  let M := steps s n
  let L := budget w (2*n*s+M) n
  let P := price L (margin w M) M
  4^p * (amplitude * (cost α β γ (17*R+4*w+1) (2*(L+4)) s (2*n))^2) *
    (P * stretch w R n)^(2*s+8)

lemma steps_eq (s n : ℕ) : steps s n = s*(2*n) + 8*n := by unfold steps;ring

lemma small_margin (hw : 0 < w) (M : ℕ) : M*margin w M < 2*w := by
  rw [margin,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith

lemma cost_split (hL : 0 ≤ L) (hr : 0 ≤ R) (hv : 0 ≤ V) :
    cost α β γ R (2*(L+4*V)) s k ≤ cost α β γ R (2*(L+4)) s k * ((1+V)^s) := by
  unfold cost
  rw [mul_assoc _ (_ ^ s),← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_assoc R,mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by nlinarith : L+4*V ≤ (L+4)*(1+V)) (by norm_num)) hr

lemma raw_split (hw : 0 < w) (hr : 1 ≤ R) (hv : 0 ≤ V) (hd : 0 < d) :
    raw α β γ w R (4*V) d s n M ≤ raw α β γ w R 4 d s n M * (1+V)^(s*(2*n)) := by
  have ha := amplitude_one
  have hl := budget_one hw (2*n*s+M) n
  have hp := price_pos hl hd M
  unfold raw
  dsimp
  rw [mul_right_comm _ (_^M),mul_assoc (amplitude^n) _ ((1+V)^(s*(2*n))),pow_mul (1+V),← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by unfold cost; positivity)
  exact cost_split (zero_le_one.trans hl) (by positivity) hv

lemma price_identity (α β γ w R : ℝ) (s p n : ℕ) :
    (4^p:ℝ)^n * raw α β γ w R 4 (margin w (steps s n)) s n (steps s n) *
      stretch w R n ^ steps s n = coefficient α β γ w R s p n ^ n := by
  unfold coefficient raw
  dsimp
  simp only [mul_pow,← pow_mul]
  unfold steps
  ring

lemma wave_gain (hw : 0 < w) (hr : 1 ≤ R)
    (hv : 0 ≤ V) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : V ≤ 16*n*(slope w R)⁻¹ * B)
    (he : C * (1+B)^steps s n ≤ (4^p)^n *
      raw α β γ w R (4*V) (margin w (steps s n)) s n (steps s n)) :
    C * (1+V)^(8*n) ≤ coefficient α β γ w R s p n ^ n := by
  let M := steps s n
  have ht : 0 ≤ 16*n*(slope w R)⁻¹ := by unfold slope; positivity
  have h0 : 0 ≤ stretch w R n := by unfold stretch; positivity
  have hd : 0 < margin w M := by unfold margin; positivity
  have hh : 1+V ≤ (1+B)*stretch w R n := by unfold stretch; nlinarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+V)^(s*(2*n)))
  rw [mul_assoc,← pow_add,Nat.add_comm (8*n),← steps_eq]
  calc
    _ ≤ C*((1+B)*stretch w R n)^M := by gcongr
    _ = C*(1+B)^M * stretch w R n ^ M := by rw [mul_pow,mul_assoc]
    _ ≤ (4^p)^n * (raw α β γ w R 4 (margin w M) s n M * (1+V)^(s*(2*n))) *
        stretch w R n ^ M :=
      mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left
        (raw_split hw hr hv hd) (by positivity))) (by positivity)
    _ = _ := by rw [← price_identity,← mul_assoc,mul_right_comm]

end Local

end TensorOS
