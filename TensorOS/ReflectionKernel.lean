module

public import TensorOS.HalfPlane
public import TensorWightman.EuclideanHilbert

@[expose] public section

/-!
# One-gap reconstruction from Euclidean Gram data

Indices may be any collection of packets, with different species,
arities and tensor components. The matrix positivity is joint across
the whole collection, allowing arbitrary repetitions and linear combinations.
Continuity and a polynomial bound are needed only on the diagonal.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
open Reconstruction (MatrixPositive)
variable {I : Type}

abbrev PairKernel (I : Type) := I → I → ℝ → ℂ

def shiftedGram (K : PairKernel I) (p q : I × ℝ≥0) := K p.1 q.1 (p.2 + q.2 : ℝ)

structure ReflectionKernel (K : PairKernel I) : Prop where
  positive : MatrixPositive (shiftedGram K)
  continuous : ∀ a, ContinuousOn (K a a) (Ici 0)
  growth : ∀ a (t : ℝ), 0 < t → Hankel.Polynomial (fun n => (K a a (n*t)).re)

namespace ReflectionKernel
variable {K : PairKernel I} (h : ReflectionKernel K)

def data : EuclideanStates.ReflectionData (I × ℝ≥0) := ⟨shiftedGram K,h.positive⟩
abbrev Space := h.data.Hilbert

def vector (a : I) (t : ℝ) : h.Space := h.data.vector (a,t.toNNReal)

lemma gram (a b : I) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪h.vector a s,h.vector b t⟫_ℂ = K a b (s+t) := by
  rw [vector, vector, h.data.inner]
  change K a b ((s.toNNReal:ℝ)+(t.toNNReal:ℝ)) = _
  rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht]

lemma norm_sq (a : I) {t : ℝ} (ht : 0 ≤ t) :
    ‖h.vector a t‖^2 = (K a a (t+t)).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h.gram a a ht ht]
  rfl

lemma norm_zero (a : I) : ‖h.vector a 0‖ = √(K a a 0).re := by
  rw [← show ‖h.vector a 0‖^2 = (K a a 0).re by simpa using h.norm_sq a le_rfl]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

lemma compatible (a b : I) : Hankel.Compatible (h.vector a) (h.vector b) := by
  intro s hs t ht
  rw [h.gram a b hs ht, h.gram a b le_rfl (add_nonneg hs ht), zero_add]

lemma continuous_vector (a : I) : ContinuousOn (h.vector a) (Ici 0) := by
  intro t ht
  have ha : ContinuousOn (fun u => (K a a u).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (h.continuous a)
  have hs : ContinuousOn (fun u => (K a a (u+u)).re) (Ici 0) :=
    ha.comp (continuousOn_id.add continuousOn_id) fun _ hu => add_nonneg hu hu
  have hk : ContinuousOn (fun u => (K a a (u+t)).re) (Ici 0) :=
    ha.comp (continuousOn_id.add continuousOn_const) fun _ hu => add_nonneg hu ht
  have hm := ((hs.sub (continuousOn_const.mul hk)).add
    (continuousOn_const (c := (K a a (t+t)).re)) : ContinuousOn (fun u =>
      (K a a (u+u)).re - 2 * (K a a (u+t)).re + (K a a (t+t)).re) (Ici 0))
  have hl := ((hm t ht).tendsto).sqrt
  change Tendsto _ _ (𝓝 (√((K a a (t+t)).re - 2 * (K a a (t+t)).re +
    (K a a (t+t)).re))) at hl
  rw [show (K a a (t+t)).re - 2 * (K a a (t+t)).re + (K a a (t+t)).re = 0 by ring,
    Real.sqrt_zero] at hl
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ),
      h.gram a a hu ht, h.norm_sq a hu, h.norm_sq a ht]
  rfl

theorem path (a : I) : Hankel.Path (h.vector a) where
  continuous := h.continuous_vector a
  hankel := h.compatible a a
  growth t ht := by
    have he : (fun n : ℕ => ‖h.vector a (n*t)‖^2) =
        fun n : ℕ => (K a a (n*(t+t))).re := by
      funext n
      rw [h.norm_sq a (by positivity), mul_add]
    rw [he]
    exact h.growth a _ (add_pos ht ht)

/-- The continuation takes its values in the original reflection completion. -/
def state (a : I) := (h.path a).extend.choose

lemma branch (a : I) : Hankel.Branch (h.vector a) (h.state a) := (h.path a).extend.choose_spec

def continuation (a b : I) (z : ℂ) := ⟪h.vector a 0,h.state b z⟫_ℂ

theorem holomorphic (a b : I) : DifferentiableOn ℂ (h.continuation a b) right :=
  (innerSL ℂ (h.vector a 0)).differentiable.comp_differentiableOn (h.branch b).holomorphic

theorem norm_le (a b : I) {z : ℂ} (hz : z ∈ right) :
    ‖h.continuation a b z‖ ≤ √(K a a 0).re * √(K b b 0).re := by
  rw [← h.norm_zero, ← h.norm_zero]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((h.branch b).bounded z hz) (norm_nonneg _))

theorem real (a b : I) {t : ℝ} (ht : 0 < t) : h.continuation a b t = K a b t := by
  rw [continuation, (h.branch b).real t ht, h.gram a b le_rfl ht.le, zero_add]

theorem mixed (a b : I) {z w : ℂ} (hz : z ∈ right) (hw : w ∈ right) :
    ⟪h.state a z,h.state b w⟫_ℂ = h.continuation a b (conj z + w) :=
  Hankel.Branch.inner (h.path a) (h.path b) (h.branch a) (h.branch b) (h.compatible a b) hz hw

theorem unique {a b : I} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f right)
    (he : ∀ t : ℝ, 0 < t → f t = K a b t) : EqOn f (h.continuation a b) right :=
  right_unique hf (h.holomorphic a b) fun t ht => (he t ht).trans (h.real a b ht).symm

end ReflectionKernel

end TensorOS
