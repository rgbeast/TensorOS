module

public import TensorOS.NewtonSeries

@[expose] public section

/-!
# Extending the interpolation identity from the grid to all real times

Only the original one-gap branches are needed to identify the real
trace. A finite induction frees one coordinate at a time.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset
open scoped Classical

lemma sample_unique {G H : ℂ → ℂ} (hg : DifferentiableOn ℂ G right)
    (hh : DifferentiableOn ℂ H right) (h : ∀ k, G (sample k) = H (sample k)) :
    EqOn G H right := by
  let s (k : ℕ) := (sample k:ℂ)
  have hi : Injective s := by
    intro j k he
    have ha := congrArg coord he
    rw [show s j = (sample j:ℂ) from rfl,show s k = (sample k:ℂ) from rfl,
      coord_node,coord_node] at ha
    rcases lt_trichotomy j k with h|h|h
    · exact (Hardy.a_ne h ha.symm).elim
    · exact h
    · exact (Hardy.a_ne h ha).elim
  have hs : Set.range s ⊆ Complex.ofReal '' Icc (1:ℝ) 2 := by
    rintro _ ⟨k,rfl⟩
    exact ⟨sample k,⟨(sample_mem k).1,(sample_mem k).2.le⟩,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,ha⟩ := (Set.infinite_range_of_injective hi).exists_accPt_of_subset_isCompact
    (isCompact_Icc.image Complex.continuous_ofReal) hs
  refine (hg.analyticOnNhd right_open).eqOn_of_preconnected_of_frequently_eq
    (hh.analyticOnNhd right_open) right_convex.isPreconnected
    (right_real.mpr (zero_lt_one.trans_le hx.1)) ?_
  apply (accPt_iff_frequently_nhdsNE.mp ha).mono
  rintro _ ⟨j,rfl⟩
  exact h j

variable {ι : Type}

def positive (x : ι → ℝ) := ∀ i, 0 < x i
def asComplex (x : ι → ℝ) (i : ι) := (x i:ℂ)
def gridValues (g : (ι → ℝ) → ℂ) (j : ι → ℕ) := g (sample ∘ j)

def OneAtATime (g : (ι → ℝ) → ℂ) :=
  ∀ i (x : ι → ℝ), positive x →
    ∃ G, DifferentiableOn ℂ G right ∧ ∀ t : ℝ, 0 < t → G t = g (update x i t)

lemma update_times (x : ι → ℂ) (hx : x ∈ times ι) (i : ι) :
    MapsTo (update x i) right (times ι) := by
  intro z hz j
  by_cases h : j = i
  · simpa [h] using hz
  rw [update_of_ne h]; exact hx j

lemma update_diff (x : ι → ℂ) (i : ι) : Differentiable ℂ (update x i) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · simp [h]
  simp [update_of_ne h]

lemma update_asComplex (x : ι → ℝ) (i : ι) (t : ℝ) :
    update (asComplex x) i (t:ℂ) = asComplex (update x i t) := by
  funext j
  by_cases h : j = i
  · simp [asComplex,h]
  simp [asComplex,update_of_ne h]

variable [Fintype ι] {g : (ι → ℝ) → ℂ} {H : (ι → ℂ) → ℂ}

lemma free_nodes (h : OneAtATime g) (hd : DifferentiableOn ℂ H (times ι))
    (he : ∀ j : ι → ℕ, H (asComplex (sample ∘ j)) = gridValues g j) (s : Finset ι) :
    ∀ x, positive x → (∀ i ∉ s, ∃ k, x i = sample k) → H (asComplex x) = g x := by
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hs
    choose j hj using fun i => hs i (notMem_empty _)
    rw [show x = sample ∘ j from funext hj]
    exact he j
  | insert i s _ ih =>
    intro x hx hs
    obtain ⟨G,hg,ha⟩ := h i x hx
    have hx' : asComplex x ∈ times ι := fun k => right_real.mpr (hx k)
    have hu := hd.comp (update_diff (asComplex x) i).differentiableOn (update_times _ hx' i)
    have hf : ∀ k, (H ∘ update (asComplex x) i) (sample k) = G (sample k) := by
      intro k
      rw [comp_apply,ha _ (sample_pos k),update_asComplex]
      apply ih
      · intro j
        by_cases e : j = i
        · simpa [e] using sample_pos k
        rw [update_of_ne e]; exact hx j
      · intro j hj
        by_cases e : j = i
        · exact ⟨k,by simp [e]⟩
        rw [update_of_ne e]
        exact hs j (by simp [e,hj])
    have hz := sample_unique hu hg hf (right_real.mpr (hx i))
    rw [comp_apply,update_asComplex,ha _ (hx i),update_eq_self] at hz
    exact hz

theorem OneAtATime.trace (h : OneAtATime g) {C : ℝ} {d : ℕ}
    (hc : Growth (gridValues g) C d) (x : ι → ℝ) (hx : positive x) :
    extend (gridValues g) (asComplex x) = g x :=
  free_nodes h hc.holomorphic (extend_grid (gridValues g)) univ x hx
    (fun i hi => (hi (mem_univ i)).elim)

end Newton

end TensorOS
