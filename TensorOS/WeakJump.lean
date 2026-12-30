module

public import TensorOS.Jump

@[expose] public section

/-!
# Vanishing of the exchange jump after compact testing

The inner limit only needs holomorphy. The full boundary value enters
in the second step, along a filter which allows arbitrarily unequal
rates for the positive imaginary gaps.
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
open MeasureTheory
open Forward (point Directions pairing slice_continuous)
open JointVacuum (adjacent)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F : AnalyticData.Family r}

def weakJump (F : AnalyticData.Family r) (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r)
    (f : Test n) (y : Events n) :=
  pairing (F i) f y - pairing (F (i ∘ σ)) (permTest σ f) y

lemma weakJump_eq (hf : Holomorphic F) (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r)
    (f : Test n) (hc : HasCompactSupport ⇑f) {y : Events n}
    (hy : y ∈ Directions (afterFirst n)) :
    weakJump F σ i f y = ∫ x, jump F σ i y x * f x := by
  have h₁ := slice_continuous (hf i).continuousOn hy
  have h₂ := (slice_continuous (hf (i ∘ σ)).continuousOn hy).comp (rearrange σ).continuous
  simp only [weakJump,Forward.pairing,perm_pair σ f (fun x => F (i ∘ σ) (point x y)),jump,sub_mul]
  exact (integral_sub
    ((h₁.mul f.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((h₂.mul f.continuous).integrable_of_hasCompactSupport hc.mul_left)).symm

theorem weakJump_inner (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin (n+2) → Index r) (k : Fin (n+1)) {δ : ℝ} (hd : 0 < δ)
    (f : Test (n+2)) (hc : HasCompactSupport ⇑f) (hs : tsupport f ⊆ Apart k) :
    Tendsto (fun ε => weakJump F (adjacent k) i f (heights k δ ε)) (𝓝[>] 0) (𝓝 0) := by
  let J (ε : ℝ) := jump F (adjacent k) i (heights k δ ε)
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hl : Tendsto (fun ε => ∫ x, J ε x * f x) (𝓝[>] 0) (𝓝 (∫ _x : Events (n+2), (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      ?_ ?_ (f.continuous.integrable_of_hasCompactSupport hc).norm (ae_of_all _ fun x => ?_)
    · filter_upwards [hp] with ε hε
      have hy := heights_inside k hd hε
      exact (((slice_continuous (hf i).continuousOn hy).sub
        ((slice_continuous (hf (i ∘ adjacent k)).continuousOn hy).comp
          (rearrange (adjacent k)).continuous)).mul f.continuous).aestronglyMeasurable
    · filter_upwards [jump_small h hf e e₃ i k hd hc hs zero_lt_one] with ε hε
      apply ae_of_all
      intro x
      by_cases hx : x ∈ tsupport f
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hε x hx).le
      simp [image_eq_zero_of_notMem_tsupport hx]
    · by_cases hx : x ∈ tsupport f
      · have ht : Tendsto (fun ε => J ε x) (𝓝[>] 0) (𝓝 0) := by
          apply Metric.tendsto_nhds.mpr
          intro r₀ hr
          simp only [dist_zero_right]
          exact (jump_small h hf e e₃ i k hd hc hs hr).mono fun _ hε => hε x hx
        simpa only [zero_mul] using! ht.mul_const (f x)
      simp [image_eq_zero_of_notMem_tsupport hx]
  rw [integral_zero] at hl
  exact hl.congr' (hp.mono fun _ hε => (weakJump_eq hf _ i f hc (heights_inside k hd hε)).symm)

def iterated : Filter (ℝ × ℝ) := (𝓝[>] 0).curry (𝓝[>] 0)

instance : NeBot iterated := by
  refine ⟨fun h => ?_⟩
  have he : ∀ᶠ _ in iterated, False := by rw [h]; simp
  rw [iterated,eventually_curry_iff] at he
  exact he.exists.choose_spec.exists.choose_spec

theorem heights_limit (k : Fin (n+1)) :
    Tendsto (uncurry (heights k)) iterated (𝓝[Directions (afterFirst (n+2))] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hh := (heights_continuous k).tendsto (0,0)
    simp only [uncurry_apply_pair,heights_zero] at hh
    apply hh.mono_left
    rw [nhds_prod_eq]
    exact curry_le_prod.trans (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
  · rw [iterated,eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with δ hd
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact heights_inside k hd he

theorem weakJump_zero (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin (n+2) → Index r) (k : Fin (n+1))
    (f : Test (n+2)) (hc : HasCompactSupport ⇑f) (hs : tsupport f ⊆ Apart k) :
    Tendsto (weakJump F (adjacent k) i f ∘ uncurry (heights k)) iterated (𝓝 0) := by
  apply Tendsto.curry (f := fun δ ε => weakJump F (adjacent k) i f (heights k δ ε))
  filter_upwards [self_mem_nhdsWithin] with δ hd
  exact weakJump_inner h hf e e₃ i k hd f hc hs

end TensorOS
