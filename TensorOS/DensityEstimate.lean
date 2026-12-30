module

public import TensorOS.DensityGrowth
public import TensorOS.UniformFlatTests

@[expose] public section

/-!
# Recovering the factorial joint estimate from the density

The argument uses a full flat pairing. A bound on an ordered patch
alone would not control arbitrary distributions on the other charts.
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

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r}
variable {n a b s : ℕ} {D : ℝ} {F : Events n → ℂ}

namespace Separated

lemma arity_cost (hn : 0 < n) (hD : 0 < D) (a : ℕ) :
    (D * (n:ℝ)^a)^n ≤ (D * Coordinates.base a)^n * (n.factorial:ℝ)^(a:ℝ) := by
  rw [Real.rpow_natCast,mul_pow,← pow_mul,Nat.mul_comm a]
  have hc : (n:ℝ)^(n*a) ≤ Coordinates.loss n a := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  apply (mul_le_mul_of_nonneg_left (hc.trans (Coordinates.loss_factorial hn a))
    (pow_nonneg hD.le n)).trans_eq
  rw [mul_pow, mul_assoc]

/-- The two polynomial exponents have different roles. The dependence on
the arity pays a factorial, while the collision exponent sets the order. -/
theorem Estimate.arity_integral
    (h : Estimate F ((D * (n:ℝ)^a)^n) (n*b)) (hn : 0 < n) (hD : 0 < D)
    (f : ZeroTest n) (hs : 2*(8+b) ≤ s) :
    ‖∫ x, F x * f.val x‖ ≤
      2 * (D * Coordinates.base a * 2^s * π^4)^n * (n.factorial:ℝ)^(a:ℝ) *
        aritySeminorm n s f.val := by
  have hl : 2*(8*n+n*b) ≤ n*s := by
    rw [show 2*(8*n+n*b) = n*(2*(8+b)) by ring]
    exact Nat.mul_le_mul_left _ hs
  have hc := uniform_cost f.val hl
  have ht := arity_cost hn hD a
  have hp := Coordinates.base_pos a
  apply (h.integral (by positivity) f).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul ht hc (cost_pos _ _ _) (by positivity)) (by positivity)).trans_eq
  simp only [mul_pow]
  ring

end Separated

/-- Return from a global noncoincident estimate to the joint test bound. -/
theorem DensityGrowth.linear (g : DensityGrowth S) (h : FullDensity S (densityOf S)) :
    OSGrowth S := by
  intro T ht
  obtain ⟨D,a,b,hD,hg⟩ := g T ht
  let s := 2*(8+b)
  have hp := Coordinates.base_pos a
  refine ⟨s,2,D * Coordinates.base a * 2^s * π^4,a,by norm_num,by positivity,?_⟩
  intro n hn i hi f
  rw [h.pair i f]
  exact (hg hn i hi).arity_integral hn hD f le_rfl

end TensorOS
