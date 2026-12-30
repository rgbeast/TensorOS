module

public import TensorOS.DiagonalEquivalence

@[expose] public section

/-!
# Testing factorial growth on compact shells

At a fixed distance from the partial diagonals, a uniform estimate in
terms of the integral of the absolute test function suffices. We retain
both the radius of the configuration and the power of the arity.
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

/-- A shell is measured in the sup norm, in the same coordinates as
the off-diagonal density estimate. -/
def InShell (f : ZeroTest n) (δ R : ℝ) :=
  ∀ y, f.val y ≠ 0 → Spacing y δ ∧ ‖y‖ ≤ R

/-- Only compact tests on shells. The extra derivative cost on general
flat tests is recovered from the geometry and reflection positivity. -/
def ShellGrowth (S : Distributions r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (D : ℝ) (a b : ℕ), 0 < D ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
      ∀ {δ R : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ R →
      ∀ f : ZeroTest n, HasCompactSupport ⇑f.val → InShell f δ R →
      ‖S i f‖ ≤ (D * (n:ℝ)^a)^n * ((1+R)/δ)^(n*b) * ∫ y, ‖f.val y‖

namespace Shell

lemma neighborhood (h : Spacing x δ) :
    {y : Events n | Spacing y (δ/2) ∧ ‖y‖ ≤ 1+‖x‖} ∈ 𝓝 x := by
  have hpair : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → δ/2 ≤ ‖y i - y j‖ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc : Continuous (fun y : Events n => ‖y i - y j‖) :=
      ((continuous_apply i).sub (continuous_apply j)).norm
    filter_upwards [hc.continuousAt.eventually
      (le_mem_nhds ((half_lt_self h.pos).trans_le (h.pair i j he)))] with y hy
    exact fun _ => hy
  have hr : ∀ᶠ y in 𝓝 x, ‖y‖ ≤ 1 + ‖x‖ :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_one_add _))
  filter_upwards [hpair,hr] with y hy hb
  exact ⟨⟨half_pos h.pos,(half_lt_self h.pos).le.trans h.le_one,hy⟩,hb⟩

/-- Normalized probes inside a slightly wider fixed shell. -/
lemma probes_on_shell (h : Spacing x δ) :
    ∃ f : ℕ → ZeroTest n, Concentrates atTop (fun k => (f k).val) x ∧
      ∀ k, InShell (f k) (δ/2) (1+‖x‖) := by
  obtain ⟨f,hf,hs⟩ := probes (neighborhood h)
  refine ⟨fun k => ⟨f k,flat_off (fun y hy => (hs k hy).1.clear)⟩,hf,?_⟩
  exact fun k y hy => hs k (subset_tsupport _ hy)

end Shell

theorem DensityGrowth.shells (g : DensityGrowth S) (h : FullDensity S (densityOf S)) :
    ShellGrowth S := by
  intro T ht
  obtain ⟨D,a,b,hd,hb⟩ := g T ht
  refine ⟨D,a,b,hd,?_⟩
  intro n hn i hi δ R hδ _ hR f hf hs
  let L := (D * (n:ℝ)^a)^n * ((1+R)/δ)^(n*b)
  have hw : ∀ y, ‖densityOf S i y * f.val y‖ ≤ L * ‖f.val y‖ := by
    intro y
    rw [norm_mul]
    by_cases hy : f.val y = 0
    · simp [hy]
    obtain ⟨hp,hr⟩ := hs y hy
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (hb hn i hi y δ hp).trans
    unfold L
    gcongr
  have hj := f.val.continuous.integrable_of_hasCompactSupport (μ := volume) hf
  rw [h.pair i f]
  apply (norm_integral_le_of_norm_le (hj.norm.const_mul L) (ae_of_all _ hw)).trans_eq
  exact integral_const_mul _ _

theorem ShellGrowth.density (g : ShellGrowth S) (h : FullDensity S (densityOf S)) :
    DensityGrowth S := by
  intro T ht
  obtain ⟨D,a,b,hd,hb⟩ := g T ht
  refine ⟨D*4^b,a,b,by positivity,?_⟩
  intro n hn i hi y δ hy
  obtain ⟨f,hf,hs⟩ := Shell.probes_on_shell hy
  have ht := hf.integral (clear_open n) hy.clear (h.moderate i).continuous
  have hδ := hy.pos
  have hu := (half_lt_self hδ).le.trans hy.le_one
  apply le_of_tendsto ht.norm
  filter_upwards with k
  rw [← h.pair i (f k)]
  have hh := hb hn i hi (half_pos hδ) hu (by positivity : 0 ≤ 1+‖y‖)
    (f k) (hf.probe k).compact (hs k)
  rw [(hf.probe k).mass,mul_one] at hh
  apply hh.trans
  have hr : (1 + (1+‖y‖))/(δ/2) ≤ 4*((1+‖y‖)/δ) := by
    field_simp
    linarith [norm_nonneg y]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr (n*b))
    (by positivity : 0 ≤ (D * (n:ℝ)^a)^n)).trans_eq
  rw [mul_pow (4:ℝ),Nat.mul_comm n b,pow_mul (4:ℝ)]
  simp only [mul_pow]
  ring

theorem shell_growth_iff (h : Basic S) : ShellGrowth S ↔ OriginalGrowth S := by
  have hd := E2.full_density h.positive h.normalized h.invariance h.symmetry
  exact Iff.trans ⟨fun g => g.density hd,fun g => g.shells hd⟩ (density_growth_iff h)

end TensorOS
