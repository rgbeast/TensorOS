module

public import TensorOS.CoreLocal

@[expose] public section

/-!
# An integral bound from local inequalities on compact tests

The proof splits a test by a smooth function with values in [0,1].
The remaining part avoids one more ball. The two majorants add to
the original one, without a factor counting patches.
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

namespace TensorOS.CompactOS
open MeasureTheory Separated Metric
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

variable {ι : Type} {L : CoreForm n}

def piece (g : CoreTest n) {x : Events n} (p : ContDiffBump x) : CoreTest n :=
  let hc : HasCompactSupport (⇑p • ⇑g.val) := g.property.1.smul_left
  ⟨hc.toSchwartzMap (p.contDiff.smul g.val.smooth'),hc,
    (tsupport_smul_subset_right ⇑p ⇑g.val).trans g.property.2⟩

lemma piece_apply (g : CoreTest n) {x : Events n} (p : ContDiffBump x) (y : Events n) :
    (piece g p).val y = p y • g.val y := rfl

lemma piece_norm (g : CoreTest n) {x : Events n} (p : ContDiffBump x) (y : Events n) :
    ‖(piece g p).val y‖ = p y * ‖g.val y‖ := by
  rw [piece_apply,norm_smul,Real.norm_of_nonneg p.nonneg]

lemma rest_norm (g : CoreTest n) {x : Events n} (p : ContDiffBump x) (y : Events n) :
    ‖(g-piece g p).val y‖ = (1-p y) * ‖g.val y‖ := by
  change ‖g.val y - p y • g.val y‖ = _
  rw [← Real.norm_of_nonneg (sub_nonneg.mpr p.le_one),← norm_smul,sub_smul,one_smul]

lemma rest_support (g : CoreTest n) {x : Events n} (p : ContDiffBump x) :
    tsupport ⇑(g-piece g p).val ⊆ tsupport ⇑g.val \ ball x p.rIn := by
  intro y hy
  have he : ⇑(g-piece g p).val = ⇑g.val - (⇑p • ⇑g.val) := rfl
  rw [he] at hy
  refine ⟨(tsupport_sub ⇑g.val (⇑p • ⇑g.val)).trans
    (union_subset Subset.rfl (tsupport_smul_subset_right ⇑p ⇑g.val)) hy,?_⟩
  intro h
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_ : y ∉ tsupport (⇑g.val - (⇑p • ⇑g.val))) hy
  filter_upwards [p.eventuallyEq_one_of_mem_ball h] with z hz
  change g.val z - p z • g.val z = (0:ℂ)
  rw [show p z = 1 from hz,one_smul,sub_self]

lemma patches (x : ι → Events n) (p : ∀ j, ContDiffBump (x j)) (b : ι → ℝ)
    (h : ∀ j, ∀ u : CoreTest n, tsupport ⇑u.val ⊆ tsupport ⇑(p j) →
      ‖L u‖ ≤ b j * ∫ y, ‖u.val y‖)
    (s : Finset ι) (g : CoreTest n)
    (hs : tsupport ⇑g.val ⊆ ⋃ j ∈ s, ball (x j) (p j).rIn)
    (w : Events n → ℝ) (hw : Integrable w) (hp : ∀ y, 0 ≤ w y)
    (hb : ∀ j ∈ s, ∀ y ∈ tsupport ⇑(p j), b j * ‖g.val y‖ ≤ w y) :
    ‖L g‖ ≤ ∫ y, w y := by
  classical
  induction s using Finset.induction_on generalizing g w with
  | empty =>
    have he : g = 0 := by
      apply Subtype.ext
      apply SchwartzMap.ext
      intro y
      by_contra hy
      simpa using hs (subset_tsupport ⇑g.val hy)
    rw [he,map_zero,norm_zero]
    exact integral_nonneg hp
  | @insert j s hj ih =>
    let u := piece g (p j)
    let v := g-u
    have hv : tsupport ⇑v.val ⊆ ⋃ i ∈ s, ball (x i) (p i).rIn := by
      intro y hy
      obtain ⟨ht,hu⟩ := rest_support g (p j) hy
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs ht)
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (hu hi').elim
      exact mem_iUnion₂.mpr ⟨i,hi,hi'⟩
    let q := fun y => p j y * w y
    have hq : Integrable q := by
      apply hw.mono' ((p j).continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      filter_upwards with y
      rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (p j).nonneg,Real.norm_of_nonneg (hp y)]
      exact mul_le_of_le_one_left (hp y) (p j).le_one
    have hu : ‖L u‖ ≤ ∫ y, q y := by
      apply (h j u (tsupport_smul_subset_left ⇑(p j) ⇑g.val)).trans
      rw [← integral_const_mul]
      apply integral_mono ((u.val.continuous.integrable_of_hasCompactSupport u.property.1).norm.const_mul
        (b j)) hq
      intro y
      change b j * ‖(piece g (p j)).val y‖ ≤ p j y * w y
      rw [piece_norm,mul_left_comm]
      by_cases hy : p j y = 0
      · simp [hy]
      exact mul_le_mul_of_nonneg_left
        (hb j (Finset.mem_insert_self _ _) y (subset_tsupport _ hy)) (p j).nonneg
    have ht : ‖L v‖ ≤ ∫ y, (w-q) y := by
      apply ih v hv _ (hw.sub hq)
      · intro y
        exact sub_nonneg.mpr (mul_le_of_le_one_left (hp y) (p j).le_one)
      intro i hi y hy
      change b i * ‖(g-piece g (p j)).val y‖ ≤ w y - p j y * w y
      rw [rest_norm,mul_left_comm,show w y - p j y * w y = (1-p j y)*w y by ring]
      exact mul_le_mul_of_nonneg_left
        (hb i (Finset.mem_insert_of_mem hi) y hy) (sub_nonneg.mpr (p j).le_one)
    calc
      ‖L g‖ = ‖L u + L v‖ := by rw [← map_add,show u+v = g by unfold v; abel]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hu ht).trans_eq (by
        simp only [Pi.sub_apply,integral_sub hw hq]; abel))

end TensorOS.CompactOS
