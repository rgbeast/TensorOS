module

public import TensorOS.PoissonHankel
public import TensorOS.PoissonLimit
public import TensorOS.VectorVitali
public import TensorOS.LogConvex

@[expose] public section

/-!
# Analytic continuation from a real reflection kernel

A continuous curve with a Hankel Gram matrix and polynomial growth
admits a unique bounded holomorphic continuation to the right half-plane.
The approximating functions are entire. No spectral measures or
holomorphic semigroups are inputs.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
def right : Set ℂ := {z | 0 < z.re}

lemma right_open : IsOpen right := isOpen_lt continuous_const Complex.continuous_re

lemma right_convex : Convex ℝ right := convex_halfSpace_gt Complex.reLm.isLinear 0

lemma right_real {t : ℝ} : (t : ℂ) ∈ right ↔ 0 < t := Iff.rfl

lemma right_add {z w : ℂ} (hz : z ∈ right) (hw : w ∈ right) : z+w ∈ right :=
  add_pos (show 0 < z.re from hz) (show 0 < w.re from hw)

lemma right_conj {z : ℂ} (hz : z ∈ right) : conj z ∈ right := hz

lemma right_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : ℂ → E} (hf : DifferentiableOn ℂ f right) (hg : DifferentiableOn ℂ g right)
    (h : ∀ t : ℝ, 0 < t → f t = g t) : EqOn f g right := by
  have h1 : ((1:ℝ) : ℂ) ∈ right := right_real.mpr one_pos
  refine (hf.analyticOnNhd right_open).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd right_open) right_convex.isPreconnected h1 ?_
  apply mem_closure_of_tendsto ((Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (1:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨h t (zero_lt_one.trans ht), fun e => (ne_of_gt ht) (Complex.ofReal_injective e)⟩

lemma right_determines :
    NormalFamily.Determines right (Complex.ofReal '' Ioi 0) := by
  refine ⟨image_subset_iff.mpr fun _ ht => right_real.mpr ht,?_⟩
  exact fun hf hg h => right_unique hf hg fun t ht => h (mem_image_of_mem _ ht)

namespace Hankel
open Poisson

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v u : ℝ → H} {V U : ℂ → H}

/-- Gram relations between two translates, including mixed components. -/
def Compatible (u v : ℝ → H) : Prop :=
  ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → ⟪u s,v t⟫_ℂ = ⟪u 0,v (s+t)⟫_ℂ

structure Path (v : ℝ → H) : Prop where
  continuous : ContinuousOn v (Ici 0)
  hankel : Symmetric v
  growth : Growth v

structure Branch (v : ℝ → H) (V : ℂ → H) : Prop where
  holomorphic : DifferentiableOn ℂ V right
  real : ∀ t : ℝ, 0 < t → V t = v t
  bounded : ∀ z ∈ right, ‖V z‖ ≤ ‖v 0‖
  limit : TendstoLocallyUniformlyOn (approx v) V atTop right

omit [CompleteSpace H] in
lemma mesh_inner (h : Compatible u v) (N i j : ℕ) :
    ⟪mesh u N i,mesh v N j⟫_ℂ = ⟪mesh u N 0, mesh v N (i+j)⟫_ℂ := by
  simp only [mesh, Nat.cast_add, Nat.cast_zero, zero_div, add_div]
  exact h _ (by positivity) _ (by positivity)

omit [CompleteSpace H] in
lemma Path.real_bound (h : Path v) (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ ‖v 0‖ :=
  contraction h.hankel h.growth t ht

lemma Path.approx_bound (h : Path v) (N : ℕ) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖approx v N z‖ ≤ ‖v 0‖ := by
  have he : mesh v N 0 = v 0 := by simp [mesh]
  have hw : 0 ≤ ((N:ℂ)*z).re := by simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hz
  suffices ‖avg (mesh v N) (N*z)‖ ≤ ‖mesh v N 0‖ from he ▸ this
  exact norm_avg (by rw [he]; exact mesh_bound h.real_bound N) (mesh_inner h.hankel N) hw

theorem Path.extend (h : Path v) : ∃ V, Branch v V := by
  have hd (N : ℕ) := (approx_diff h.real_bound N).differentiableOn (s := right)
  have hb := VectorVitali.bounded right_open (F := approx v)
    (fun n z hz => h.approx_bound n z (le_of_lt hz))
  have hr (t : ℝ) (ht : 0 < t) := approx_real h.real_bound ht.le (h.continuous t ht.le)
  have hc : ∀ z ∈ Complex.ofReal '' Ioi 0, CauchySeq (fun n => approx v n z) := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hr t ht).cauchySeq
  obtain ⟨V,hV,hL⟩ := VectorVitali.limit right_open hd hb right_determines hc
  refine ⟨V,hV,fun t ht => tendsto_nhds_unique (hL.tendsto_at (right_real.mpr ht)) (hr t ht),
    fun z hz => ?_,hL⟩
  exact le_of_tendsto (hL.tendsto_at hz).norm
    (Eventually.of_forall fun n => h.approx_bound n z (le_of_lt hz))

lemma Branch.unique (h : Branch v V) (k : Branch v U) : EqOn V U right :=
  right_unique h.holomorphic k.holomorphic fun t ht => (h.real t ht).trans (k.real t ht).symm

theorem Branch.inner (h : Path u) (k : Path v) (hu : Branch u U) (hv : Branch v V)
    (he : Compatible u v) {z w : ℂ} (hz : z ∈ right) (hw : w ∈ right) :
    ⟪U z,V w⟫_ℂ = ⟪u 0,V (conj z+w)⟫_ℂ := by
  have ht := (hu.limit.tendsto_at hz).inner (𝕜 := ℂ) (hv.limit.tendsto_at hw)
  have hs := (tendsto_const_nhds (x := u 0)).inner (𝕜 := ℂ)
    (hv.limit.tendsto_at (right_add (right_conj hz) hw))
  refine tendsto_nhds_unique (ht.congr' ?_) hs
  filter_upwards with N
  have h0 : mesh u N 0 = u 0 := by simp [mesh]
  simp only [approx, avg_inner (mesh_bound h.real_bound N) (mesh_bound k.real_bound N)
    (mesh_inner he N), map_mul, map_natCast, h0, mul_add]

end Hankel

end TensorOS
