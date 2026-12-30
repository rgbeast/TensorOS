module

public import TensorOS.ShellBounds

@[expose] public section

/-!
# A channel-by-channel sufficient condition

The shell estimate used for the comparison with the multichannel
system of Boston fixes the factorial exponent at two. It uses Euclidean
distance and has no dependence on the radius of the support. Only
this inequality is transferred here. The axioms are those of TensorOS.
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
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {δ R : ℝ}
variable {S : Distributions r} {A : Schwinger r} {x : Events n}

namespace Shell

/-- Separation in the Euclidean norm on each difference, measured
by its square. The joint sup norm still specifies the topology. -/
def EuclideanSep (y : Events n) (δ : ℝ) :=
  ∀ j k, j ≠ k → δ^2 ≤ ∑ l, (y j l - y k l)^2

lemma of_spacing (h : Spacing x δ) : EuclideanSep x δ := by
  intro j k hjk
  obtain ⟨q,hq⟩ := AxisGrid.maximal (x j - x k)
  have hd := pow_le_pow_left₀ h.pos.le (h.pair j k hjk) 2
  rw [← hq,sq_abs,Pi.sub_apply] at hd
  exact hd.trans (Finset.single_le_sum (f := fun l => (x j l - x k l)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ q))

lemma inverse_power (i : Fin n → Index r) (p : Index r → ℕ) (δ : ℝ) :
    δ ^ (-(∑ j, (p (i j) : ℤ))) = (δ⁻¹)^(∑ j, p (i j)) := by
  rw [← Nat.cast_sum,_root_.zpow_neg,zpow_natCast,inv_pow]

end Shell

/-- Positive arities of the per-channel compact shell estimate. -/
def ChannelShell (S : Distributions r) : Prop :=
  ∃ (C : Index r → ℝ) (p : Index r → ℕ), (∀ j, 1 ≤ C j) ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, ∀ {δ : ℝ}, 0 < δ →
    ∀ f : ZeroTest n, HasCompactSupport ⇑f.val →
    (∀ y, f.val y ≠ 0 → Shell.EuclideanSep y δ) →
      ‖S i f‖ ≤ (∏ j, C (i j)) * (n.factorial : ℝ)^2 *
        (1 + (δ⁻¹)^(∑ j, p (i j))) * ∫ y, ‖f.val y‖

theorem Shell.domination (C : Index r → ℝ) (p : Index r → ℕ) (hc : ∀ j, 1 ≤ C j)
    {T : Set Tag} (ht : T.Finite) :
    ∃ (D : ℝ) (q : ℕ), 0 < D ∧ ∀ {n : ℕ}, 0 < n →
      ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
      ∀ {δ R : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ R →
        (∏ j, C (i j)) * (n.factorial : ℝ)^2 * (1 + (δ⁻¹)^(∑ j, p (i j))) ≤
          (D * (n:ℝ)^2)^n * ((1+R)/δ)^(n*q) := by
  obtain ⟨M,hM⟩ := ((components.finite r ht).image C).bddAbove
  obtain ⟨q,hq⟩ := ((components.finite r ht).image p).bddAbove
  let D := max 1 M
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨2*D,q,by positivity,?_⟩
  intro n hn i hi δ R hd hu hr
  have hprod : (∏ j, C (i j)) ≤ D^n := by
    have hp : (∏ j, C (i j)) ≤ ∏ _ : Fin n, D :=
      Finset.prod_le_prod₀ (fun j _ => zero_le_one.trans (hc _))
        (fun j _ => (hM (mem_image_of_mem C (hi j))).trans (le_max_right ..))
    simpa using hp
  have hsum : (∑ j, p (i j)) ≤ n*q := by
    have hp : (∑ j, p (i j)) ≤ ∑ _ : Fin n, q :=
      Finset.sum_le_sum fun j _ => hq (mem_image_of_mem p (hi j))
    simpa using hp
  have hinv : 1 ≤ δ⁻¹ := one_le_inv₀ hd |>.mpr hu
  have hscale : δ⁻¹ ≤ (1+R)/δ := by
    rw [← one_div]
    gcongr
    linarith
  have hpow : (δ⁻¹)^(∑ j, p (i j)) ≤ ((1+R)/δ)^(n*q) := by
    apply (pow_le_pow_right₀ hinv hsum).trans
    gcongr
  have hfac : (n.factorial : ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hsum' : 1 + (δ⁻¹)^(∑ j, p (i j)) ≤ (2:ℝ)^n * ((1+R)/δ)^(n*q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      hn.ne') (by positivity))
    linarith [show (1:ℝ) ≤ ((1+R)/δ)^(n*q) from one_le_pow₀ (hinv.trans hscale)]
  apply (mul_le_mul (mul_le_mul hprod (pow_le_pow_left₀ (by positivity) hfac 2)
    (by positivity) (by positivity)) hsum' (by positivity) (by positivity)).trans_eq
  rw [mul_pow (_ * _),mul_pow (2:ℝ),← pow_mul,← pow_mul,Nat.mul_comm n 2]
  ring

theorem ChannelShell.shells (g : ChannelShell S) : ShellGrowth S := by
  obtain ⟨C,p,hc,hg⟩ := g
  intro T ht
  obtain ⟨D,q,hD,hh⟩ := Shell.domination C p hc ht
  refine ⟨D,2,q,hD,?_⟩
  intro n hn i hi δ R hd hu hr f hf hs
  exact (hg hn i hd f hf (fun y hy => Shell.of_spacing (hs y hy).1)).trans
    (mul_le_mul_of_nonneg_right (hh hn i hi hd hu hr) (integral_nonneg fun _ => norm_nonneg _))

theorem ChannelShell.original (g : ChannelShell S) (h : Basic S) : OriginalGrowth S :=
  (shell_growth_iff h).mp g.shells

end TensorOS
