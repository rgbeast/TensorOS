module

public import TensorOS.ChannelShell

@[expose] public section

/-!
# Sharp compact shell bounds and point estimates with the same constants
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Shell

open MeasureTheory Separated
open scoped Forward
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}
variable {A : Schwinger r} {S : Distributions r}

variable {x : Events n} {δ ρ : ℝ} {b : ℕ}
variable {i : Fin n → Index r} {L : ℝ → ℝ}

lemma EuclideanSep.injective (h : EuclideanSep x δ) (hδ : 0 < δ) : Injective x := by
  intro i j he
  by_contra hn
  have ht := h i j hn
  simp only [he,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    Finset.sum_const_zero] at ht
  exact (sq_pos_of_pos hδ).not_ge ht

lemma EuclideanSep.near (h : EuclideanSep x δ) (hr : 0 < ρ) (hd : ρ < δ) :
    {y : Events n | EuclideanSep y ρ} ∈ 𝓝 x := by
  change ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → ρ^2 ≤ ∑ l, (y i l - y j l)^2
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases he : i = j
  · exact Eventually.of_forall fun _ hn => (hn he).elim
  have hc : Continuous (fun y : Events n => ∑ l, (y i l - y j l)^2) := by fun_prop
  have hl := lt_of_lt_of_le (pow_lt_pow_left₀ hd hr.le (by decide : 2 ≠ 0)) (h i j he)
  filter_upwards [hc.continuousAt.eventually (le_mem_nhds hl)] with y hy
  exact fun _ => hy

/-- Pointwise bound implies the estimate even for noncompact flat tests. -/
theorem integral_bound (d : FullDensity S A) (hb : b ≠ 0)
    (hL : 0 ≤ L δ) (g : ∀ x, EuclideanSep x δ → ‖A i x‖^b ≤ L δ)
    (f : ZeroTest n) (hs : ∀ y, f.val y ≠ 0 → EuclideanSep y δ) :
    ‖S i f‖^b ≤ L δ * (∫ x, ‖f.val x‖)^b := by
  let M := L δ ^ ((b:ℝ)⁻¹)
  have hp : 0 ≤ M := Real.rpow_nonneg hL _
  have hm : M^b = L δ := Real.rpow_inv_natCast_pow hL hb
  have hw (x : Events n) : ‖A i x * f.val x‖ ≤ M * ‖f.val x‖ := by
    rw [norm_mul]
    by_cases hz : f.val x = 0
    · simp [hz]
    have he : ‖A i x‖ ≤ M :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) hp hb).mp ((g x (hs x hz)).trans_eq hm.symm)
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have ha : ‖S i f‖ ≤ M * ∫ x, ‖f.val x‖ := by
    rw [d.pair]
    exact (norm_integral_le_of_norm_le (f.val.integrable.norm.const_mul M) (ae_of_all _ hw)).trans_eq
      (integral_const_mul _ _)
  apply (pow_le_pow_left₀ (norm_nonneg _) ha b).trans_eq
  rw [mul_pow,hm]

/-- Conversely, only the compact estimate is needed. First probe a
slightly smaller separation, then take its limit from below. -/
theorem point_bound (d : FullDensity S A)
    (hl : ∀ t, 0 < t → ContinuousAt L t)
    (g : ∀ {ρ : ℝ}, 0 < ρ → ∀ f : ZeroTest n, HasCompactSupport ⇑f.val →
      (∀ y, f.val y ≠ 0 → EuclideanSep y ρ) →
      ‖S i f‖^b ≤ L ρ * (∫ x, ‖f.val x‖)^b)
    (hδ : 0 < δ) (hs : EuclideanSep x δ) :
    ‖A i x‖^b ≤ L δ := by
  apply ge_of_tendsto ((hl δ hδ).continuousWithinAt (s := Iio δ)).tendsto
  filter_upwards [Ioo_mem_nhdsLT hδ] with ρ hρ
  obtain ⟨f,hf,hu⟩ := probes (hs.near hρ.1 hρ.2)
  have ht := hf.integral (clear_open n) (hs.injective hδ) (d.moderate i).continuous
  apply le_of_tendsto (ht.norm.pow b)
  filter_upwards with k
  let u : ZeroTest n := ⟨f k,flat_off fun _ hy => EuclideanSep.injective (hu k hy) hρ.1⟩
  have ha := g hρ.1 u (hf.probe k).compact (fun _ hy => hu k (subset_tsupport _ hy))
  rw [d.pair,show (∫ x, ‖u.val x‖) = 1 from (hf.probe k).mass,one_pow,mul_one] at ha
  exact ha

theorem sharp_iff (d : FullDensity S A) (hb : b ≠ 0)
    (hc : ∀ t, 0 < t → ContinuousAt L t) (hn : ∀ t, 0 < t → 0 ≤ L t) :
    (∀ {ρ : ℝ}, 0 < ρ → ∀ f : ZeroTest n, HasCompactSupport ⇑f.val →
      (∀ y, f.val y ≠ 0 → EuclideanSep y ρ) →
      ‖S i f‖^b ≤ L ρ * (∫ x, ‖f.val x‖)^b) ↔
    ∀ {ρ : ℝ}, 0 < ρ → ∀ y, EuclideanSep y ρ → ‖A i y‖^b ≤ L ρ :=
  ⟨fun g _ h _ => point_bound d hc g h,
    fun g t h f _ => integral_bound d hb (hn t h) (g h) f⟩

def PointChannels (A : Schwinger r) :=
  ∃ (C : Index r → ℝ) (p : Index r → ℕ), (∀ j, 1 ≤ C j) ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, ∀ {δ : ℝ}, 0 < δ →
    ∀ y, EuclideanSep y δ →
      ‖A i y‖ ≤ (∏ j, C (i j)) * (n.factorial : ℝ)^2 *
        (1 + (δ⁻¹)^(∑ j, p (i j)))

theorem channel_iff (d : FullDensity S A) : ChannelShell S ↔ PointChannels A := by
  have key (C : Index r → ℝ) (p : Index r → ℕ) (hc : ∀ j, 1 ≤ C j)
      {n : ℕ} (i : Fin n → Index r) :=
    sharp_iff (L := fun δ => (∏ j, C (i j)) * (n.factorial:ℝ)^2 *
      (1 + (δ⁻¹)^(∑ j, p (i j)))) (i := i) d one_ne_zero
      (fun t ht => by have := ht.ne'; fun_prop)
      (fun t ht => by have hu := Finset.prod_nonneg (s := Finset.univ)
                         (fun j _ => zero_le_one.trans (hc (i j)))
                      positivity)
  simp only [pow_one] at key
  constructor <;> rintro ⟨C,p,hc,h⟩
  · exact ⟨C,p,hc,fun {_} n i => (key C p hc i).mp (h n i)⟩
  exact ⟨C,p,hc,fun {_} n i => (key C p hc i).mpr (h n i)⟩

end TensorOS.Shell
