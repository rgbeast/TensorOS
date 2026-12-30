module

public import TensorOS.WaveCost
public import TensorOS.PowerBound

@[expose] public section

/-!
# Uniform polynomial dependence of the localized density bound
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
namespace Scale.Controls
open Local TensorOS.Oscillation
variable {X : Type} {ρ : Scale X} {w R D : X → ℝ} {a m : X → ℕ}

lemma steps_bound (ha : ρ.Controls fun x => (a x:ℝ)) (s : ℕ) :
    ρ.Controls (fun x => (steps s (a x):ℝ)) := by
  simp only [steps,Nat.cast_mul]
  exact ha.scale (Nat.cast_nonneg _)

lemma orders_bound (ha : ρ.Controls fun x => (a x:ℝ)) (s : ℕ) :
    ρ.Controls (fun x => ((2*a x*s+steps s (a x):ℕ):ℝ)) := by
  simp only [Nat.cast_add,Nat.cast_mul]
  exact ((ha.scale (Nat.cast_nonneg 2)).mul (ρ.fixed (Nat.cast_nonneg s))).add
    (ha.steps_bound s)

lemma budget_bound (ha : ρ.Controls fun x => (a x:ℝ)) (hw : ρ.Controls fun x => (w x)⁻¹)
    (hm : ρ.Controls fun x => (m x:ℝ)) :
    ρ.Controls fun x => budget (w x) (m x) (a x) :=
  (ha.mul ((hw.scale (by norm_num : (0:ℝ) ≤ 256)).mul ((hm.plus zero_le_one).pow 3))).left
    zero_le_one

lemma cost_bound (hR : ρ.Controls R) (hD : ρ.Controls D)
    (ha : ρ.Controls fun x => (a x:ℝ)) (α β γ : ℝ) (s : ℕ) :
    ρ.Controls fun x => cost α β γ (R x) (D x) s (a x) :=
  ((ha.pow ⌈γ⌉₊).scale (by positivity : (0:ℝ) ≤ max 1 α * max 1 β)).mul ((hR.mul hD).pow s)

lemma price_bound (hD : ρ.Controls D) (hw : ρ.Controls fun x => (w x)⁻¹)
    (hm : ρ.Controls fun x => (m x:ℝ)) :
    ρ.Controls fun x => price (D x) (margin (w x) (m x)) (m x) := by
  simp only [price,margin,inv_div]
  simp only [div_eq_mul_inv]
  exact ((hm.add hD).add ((hm.plus zero_le_one).mul hw)).scale (by positivity : 0 ≤ π+1)

lemma stretch_bound (ha : ρ.Controls fun x => (a x:ℝ)) (hw : ρ.Controls fun x => (w x)⁻¹)
    (hR : ρ.Controls R) : ρ.Controls fun x => stretch (w x) (R x) (a x) := by
  simp only [stretch,Local.slope,inv_div]
  simp only [div_eq_mul_inv]
  exact ((ha.scale (by norm_num : (0:ℝ) ≤ 16)).mul
    ((hR.scale (by norm_num : (0:ℝ) ≤ 2)).mul hw)).left zero_le_one

theorem coefficient_bound (ha : ρ.Controls fun x => (a x:ℝ)) (hw : ρ.Controls fun x => (w x)⁻¹)
    (hu : ρ.Controls w) (hR : ρ.Controls R) (α β γ : ℝ) (s p : ℕ) :
    ρ.Controls fun x => coefficient α β γ (w x) (R x) s p (a x) * π^4 := by
  have hl := ha.budget_bound hw (ha.orders_bound s)
  have he : ρ.Controls (fun x => ((2*a x:ℕ):ℝ)) := by
    simp only [Nat.cast_mul]
    exact ha.scale (Nat.cast_nonneg 2)
  have hb := ((hR.scale (by norm_num : (0:ℝ) ≤ 17)).add
    (hu.scale (by norm_num : (0:ℝ) ≤ 4))).plus zero_le_one
  have hd := (hl.plus (by norm_num : (0:ℝ) ≤ 4)).scale (by norm_num : (0:ℝ) ≤ 2)
  have hc := hb.cost_bound hd he α β γ s
  have hp := hl.price_bound hw (ha.steps_bound s)
  have ht := ha.stretch_bound hw hR
  exact ((((hc.pow 2).scale (zero_le_one.trans amplitude_one)).scale
    (by positivity : (0:ℝ) ≤ 4^p)).mul ((hp.mul ht).pow (2*s+8))).mul
    (ρ.fixed (by positivity : (0:ℝ) ≤ π^4))

end Scale.Controls

end TensorOS
