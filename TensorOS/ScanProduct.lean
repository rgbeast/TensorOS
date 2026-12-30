module

public import TensorOS.ShrinkingArcs
public import TensorOS.SlabCover
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Real normalized product tests following the shrinking configurations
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


namespace TensorOS.Scan

open TopologicalSpace Metric
open scoped InnerProductSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Tag : Type} {r : Tag → ℕ} {A : Schwinger r} {S : Distributions r}

open CompactOS MeasureTheory

def width (k : ℕ) : ℝ := 1/2^k

lemma width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

lemma width_limit (m : ℕ) : Tendsto (fun k : ℕ => (k:ℝ)^m * width k) atTop (𝓝 0) := by
  simp only [width,mul_one_div]
  exact tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num)

structure ProbeProduct (n : ℕ) extends Slab n where
  normalized : Probe toSlab.test
  nonnegative : ∀ i y, 0 ≤ (toSlab.f i y).re

def bump {x : Point} (p : ContDiffBump x) : Site :=
  ((p.hasCompactSupport_normed (μ := volume)).comp_left (g := Complex.ofRealCLM)
    (map_zero _)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp p.contDiff_normed)

lemma bump_close {x : Point} (p : ContDiffBump x) :
    tsupport ⇑(bump p) ⊆ closedBall x p.rOut := by
  rw [← p.tsupport_normed_eq (μ := volume)]
  exact tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) (p.normed volume)

lemma bump_compact {x : Point} (p : ContDiffBump x) : HasCompactSupport ⇑(bump p) :=
  (p.hasCompactSupport_normed (μ := volume)).comp_left (g := Complex.ofRealCLM) (map_zero _)

variable {y : Events n}

lemma bump_product (p : ∀ i, ContDiffBump (y i)) :
    Probe (product fun i => bump (p i)) := by
  refine ⟨product_compact _ (fun i => bump_compact (p i)),?_,?_⟩
  · simp only [product_apply]
    rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => Point)
      (fun i u => bump (p i) u)]
    refine Finset.prod_eq_one fun i _ => ?_
    change (∫ u, ((p i).normed volume u : ℂ)) = 1
    rw [integral_complex_ofReal,(p i).integral_normed,Complex.ofReal_one]
  simp only [product_apply,norm_prod]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => Point)
    (fun i u => ‖bump (p i) u‖)]
  refine Finset.prod_eq_one fun i _ => ?_
  change (∫ u, ‖((p i).normed volume u : ℂ)‖) = 1
  simp only [Complex.norm_real,Real.norm_of_nonneg ((p i).nonneg_normed _),(p i).integral_normed]

lemma existence (hy : y ∈ positiveTimes n) (k : ℕ) :
    ∃ p : ProbeProduct n, tsupport ⇑p.test ⊆ closedBall y (width k) := by
  obtain ⟨d,hd,hb,hs⟩ := window_width hy
  let s : CompactOS.Window n :=
    ⟨fun j => y j 0 - d,fun j => y j 0 + d,fun j => sub_pos.mpr (hb j),
      fun j => by linarith,hs⟩
  let δ := min d (width k)
  have hp : 0 < δ := lt_min hd (width_pos k)
  let p (i : Fin n) : ContDiffBump (y i) := ⟨δ/2,δ,half_pos hp,half_lt_self hp⟩
  let f := fun i => bump (p i)
  have hm (i) (z : Point) (hz : z ∈ tsupport ⇑(f i)) : ‖z - y i‖ ≤ δ := by
    simpa only [dist_eq_norm] using mem_closedBall.mp (bump_close (p i) hz)
  have ht : s.contains f := by
    intro i z hz
    have ha : |z 0 - y i 0| ≤ d := (norm_le_pi_norm (z - y i) 0).trans
      ((hm i z (subset_tsupport _ hz)).trans (min_le_left _ _))
    rcases abs_le.mp ha with ⟨hu,hw⟩
    change y i 0 - d ≤ z 0 ∧ z 0 ≤ y i 0 + d
    constructor <;> linarith
  let a : Slab n := ⟨s,f,fun i => bump_compact (p i),fun _ _ => rfl,ht⟩
  refine ⟨⟨a,bump_product p,fun i z => (p i).nonneg_normed z⟩,?_⟩
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (width_pos k).le).mpr fun i =>
    (hm i (z i) (product_support f hz i)).trans (min_le_right _ _)

variable (x : Pos n)

def productAt (j k : ℕ) := (existence (positive x j k) k).choose

theorem product_close (j k : ℕ) :
    tsupport ⇑(productAt x j k).test ⊆ closedBall (center x j k) (width k) :=
  (existence (positive x j k) k).choose_spec

theorem shrink (u : ℕ → ℕ) {U : Set (Events n)} (h : U ∈ 𝓝 x.val) :
    ∀ᶠ k in atTop, tsupport ⇑(productAt x (u k) k).test ⊆ U := by
  obtain ⟨δ,hδ,hs⟩ := nhds_basis_closedBall.mem_iff.mp h
  have ht : Tendsto width atTop (𝓝 0) := by simpa using width_limit 0
  have hm := ht.add (tendsto_iff_dist_tendsto_zero.mp (converges x u))
  rw [add_zero] at hm
  filter_upwards [hm.eventually (ge_mem_nhds hδ)] with k hk
  intro z hz
  exact hs (mem_closedBall.mpr ((dist_triangle z (center x (u k) k) x.val).trans
    ((add_le_add_left (mem_closedBall.mp (product_close x _ _ hz)) _).trans hk)))

end TensorOS.Scan
