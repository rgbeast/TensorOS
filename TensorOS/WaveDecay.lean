module

public import TensorOS.WaveCost

@[expose] public section

/-!
# Integrable decay of the Fourier transform of local Schwinger data

Any covector is handled by one of four nearby rotations and one
reflection cut. All constants here depend only on the arity, the OS II
parameters, the maximum rank, the support radius and the time margin.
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
open TensorOS.Oscillation Local
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {T : Set Tag} {p : ℕ} {x : Events n} {ξ : Phase n}

lemma Local.coefficient_pos (α β γ : ℝ) (hw : 0 < w) (hr : 1 ≤ R) (s p : ℕ) (hn : 0 < n) :
    0 < coefficient α β γ w R s p n := by
  have ha := amplitude_one
  have hl := budget_one hw (2*n*s+steps s n) n
  have hp := price_pos hl (by unfold margin; positivity : 0 < margin w (steps s n)) (steps s n)
  have ht : 0 < stretch w R n := by unfold stretch slope; positivity
  unfold coefficient
  dsimp
  unfold cost
  positivity

theorem WindowGrowth.wave_decay (g : WindowGrowth S (components r T) (2*n) s α β γ)
    (unit : Normalized S) (et : E1 S) (e : E2 S) (hp : ∀ t ∈ T, r t ≤ p)
    (hn : 0 < n) (hx : Patch x w R)
    (i : Fin n → Index r) (hi : ∀ j, i j ∈ components r T)
    (hξ : Oscillation.Pure ξ) {f : ZeroTest n} (hf : Wave hx.width x ξ f) :
    ‖S i f‖ * (1+‖ξ‖)^(8*n) ≤ coefficient α β γ w R s p n ^ n := by
  obtain ⟨k,hk,j,hj⟩ := View.select hn hx.slope_pos hx.slope_le ξ
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk.le
  subst n
  have hw := hx.width
  apply wave_gain hw hx.large (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hj
  exact rotated_cut hx g unit et e hp (by omega)
    (by unfold steps;positivity) (by unfold margin;positivity) (small_margin hw _) i hi hξ j hf

end TensorOS
