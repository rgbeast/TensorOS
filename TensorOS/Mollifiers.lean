module

public import TensorOS.SeamMeasure

@[expose] public section

/-!
# Normalized compact probes in an open configuration space

The probes can be chosen independently at every ordered configuration.
Joining two families and translating a family preserve normalization
and concentration.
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
open MeasureTheory Metric
variable {n m : ℕ} {ι κ : Type} {L : Filter ι} {M : Filter κ}

structure Probe (f : Test n) : Prop where
  compact : HasCompactSupport ⇑f
  total : (∫ x, f x) = 1
  mass : (∫ x, ‖f x‖) = 1

lemma Probe.pair {f : Test n} {g : Test m} (h : Probe f) (k : Probe g) :
    Probe (reflectedProduct f g) :=
  ⟨reflected_compact h.compact k.compact,
    by rw [integral_reflected,h.total,k.total,map_one,one_mul],
    by rw [integral_norm_reflected,h.mass,k.mass,one_mul]⟩

lemma Probe.translate {f : Test n} (h : Probe f) (a : Point) : Probe (shiftTest a f) :=
  ⟨h.compact.comp_homeomorph (Homeomorph.subRight (fun _ => a)),
    (integral_sub_right_eq_self f (fun _ => a)).trans h.total,
    (integral_sub_right_eq_self (fun x => ‖f x‖) (fun _ => a)).trans h.mass⟩

def bumpTest {x : Events n} (p : ContDiffBump x) : Test n :=
  ((p.hasCompactSupport_normed (μ := volume)).comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp p.contDiff_normed)

lemma bump_probe {x : Events n} (p : ContDiffBump x) : Probe (bumpTest p) := by
  refine ⟨(p.hasCompactSupport_normed (μ := volume)).comp_left (g := Complex.ofRealCLM) (map_zero _),?_,?_⟩
  · change (∫ y, (p.normed volume y : ℂ)) = 1
    rw [integral_complex_ofReal, p.integral_normed, Complex.ofReal_one]
  · change (∫ y, ‖(p.normed volume y : ℂ)‖) = 1
    simp only [Complex.norm_real, Real.norm_of_nonneg (p.nonneg_normed _), p.integral_normed]

lemma bump_inside {x : Events n} (p : ContDiffBump x) :
    tsupport ⇑(bumpTest p) ⊆ closedBall x p.rOut := by
  rw [← p.tsupport_normed_eq (μ := volume)]
  exact tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) (p.normed volume)

structure Concentrates (L : Filter ι) (f : ι → Test n) (x : Events n) : Prop where
  probe : ∀ k, Probe (f k)
  shrink : ∀ V ∈ 𝓝 x, ∀ᶠ k in L, tsupport ⇑(f k) ⊆ V

lemma probes {x : Events n} {V : Set (Events n)} (hv : V ∈ 𝓝 x) :
    ∃ f : ℕ → Test n, Concentrates atTop f x ∧ ∀ k, tsupport ⇑(f k) ⊆ V := by
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.mem_iff.mp hv
  let r (k : ℕ) := min R (1 / ((k:ℝ)+1))
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  let p (k : ℕ) : ContDiffBump x := ⟨r k/2,r k,half_pos (hr k),half_lt_self (hr k)⟩
  refine ⟨fun k => bumpTest (p k),⟨fun _ => bump_probe _,?_⟩,fun k =>
    (bump_inside (p k)).trans ((closedBall_subset_closedBall (min_le_left _ _)).trans hs)⟩
  intro U hU
  obtain ⟨δ,hδ,he⟩ := nhds_basis_closedBall.mem_iff.mp hU
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hδ)]
    with k hk
  exact (bump_inside (p k)).trans ((closedBall_subset_closedBall
    ((min_le_right _ _).trans hk)).trans he)

namespace Concentrates
variable {f : ι → Test n} {g : ι → Test m} {x : Events n} {y : Events m}

lemma comp (h : Concentrates L f x) {u : κ → ι} (hu : Tendsto u M L) :
    Concentrates M (f ∘ u) x :=
  ⟨fun _ => h.probe _,fun _ hV => hu.eventually (h.shrink _ hV)⟩

lemma pair (h : Concentrates L f x) (k : Concentrates L g y) :
    Concentrates L (fun i => reflectedProduct (f i) (g i)) (glue x y) := by
  refine ⟨fun _ => (h.probe _).pair (k.probe _),fun U hU => ?_⟩
  have hu : (seam n m) ⁻¹' U ∈ 𝓝 (x,y) := (seam n m).continuous.continuousAt hU
  obtain ⟨V,hV,W,hW,hvw⟩ := mem_nhds_prod_iff.mp hu
  filter_upwards [h.shrink _ hV,k.shrink _ hW] with i hi hj z hz
  have hz' := reflected_support hz
  have h' : glue (first n m z) (second n m z) ∈ U :=
    hvw (a := (first n m z, second n m z)) ⟨hi hz'.1,hj hz'.2⟩
  rwa [glue_first_second] at h'

lemma shift (h : Concentrates L f x) (a : Point) :
    Concentrates L (fun k => shiftTest a (f k)) (x + fun _ => a) := by
  refine ⟨fun k => (h.probe k).translate a,fun V hV => ?_⟩
  have hpre : (fun y : Events n => y + fun _ => a) ⁻¹' V ∈ 𝓝 x :=
    (continuous_id.add continuous_const).continuousAt hV
  filter_upwards [h.shrink _ hpre] with k hk y hy
  have hh : y - (fun _ => a) + (fun _ => a) ∈ V := hk
    (tsupport_comp_subset_preimage (f k)
      (continuous_id.sub (continuous_const (y := fun _ => a))) hy)
  rwa [sub_add_cancel] at hh

lemma integral {A : Events n → ℂ} {U : Set (Events n)} (h : Concentrates L f x)
    (ho : IsOpen U) (hx : x ∈ U) (ha : ContinuousOn A U) :
    Tendsto (fun k => ∫ y, A y * f k y) L (𝓝 (A x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := (ha.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))
  filter_upwards [h.shrink _ (ho.mem_nhds hx),h.shrink _ he] with k hk hu
  have hi := pairing_integrable ho ha (h.probe k).compact hk
  have hj := (f k).continuous.integrable_of_hasCompactSupport (μ := volume) (h.probe k).compact
  rw [dist_eq_norm]
  have e : (∫ y, A x * f k y) = A x := by
    rw [integral_const_mul, (h.probe k).total, mul_one]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  conv_lhs => rhs; rw [← e]
  rw [← integral_sub hi (hj.const_mul (A x))]
  have hs : (∫ y, ε/2 * ‖f k y‖) = ε/2 := by
    rw [integral_const_mul, (h.probe k).mass, mul_one]
  refine (norm_integral_le_of_norm_le (hj.norm.const_mul (ε/2)) ?_).trans_eq hs
  filter_upwards with y
  rw [← sub_mul, norm_mul]
  by_cases hy : f k y = 0
  · simp [hy]
  · have hlt : dist (A y) (A x) < ε/2 := hu (subset_tsupport _ hy)
    rw [dist_eq_norm] at hlt
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

end Concentrates

end TensorOS
