module

public import TensorOS.ScanCode

@[expose] public section

/-!
# Identification from one germ for arbitrary compact functionals with an analytic density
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

open MeasureTheory CompactOS Separated
open Laplace.Germ (cell close_cell)
variable {n : ℕ} {L K : CoreForm n} {v : Events n → ℂ} {Tag : Type} {r : Tag → ℕ}

/-- No rotation law, positivity, or uniform growth is needed here. -/
structure Trace (L : CoreForm n) (v : Events n → ℂ) : Prop where
  analytic : AnalyticOnNhd ℝ v (clear n)
  pair : ∀ f : CoreTest n, L f = ∫ y, v y * f.val y

def Regular (L : CoreForm n) := ∃ v, Trace L v

theorem Trace.integrable (h : Trace L v) (f : CoreTest n) :
    Integrable (fun y => v y * f.val y) :=
  pairing_integrable (clear_open _) h.analytic.continuousOn f.property.1 f.property.2

theorem from_basic {S : Distributions r} (h : Basic S) (i : Fin n → Index r) :
    Regular (restrict S i) :=
  let d := E2.full_density h.positive h.normalized h.invariance h.symmetry
  ⟨densityOf S i,d.analytic i,fun f => d.pair i (includeTest n f)⟩

theorem mixture {T : Type} [Fintype T] (U : T → CoreForm n)
    (h : ∀ t, Regular (U t)) (c : T → ℂ) : Regular (∑ t, c t • U t) := by
  unfold Regular at h
  choose v g using h
  refine ⟨fun x => ∑ t, c t * v t x,?_,?_⟩
  · intro x hx
    apply Finset.univ.analyticAt_fun_sum
    exact fun t _ => analyticAt_const.mul ((g t).analytic x hx)
  intro f
  have hi (t : T) (_ : t ∈ Finset.univ) := ((g t).integrable f).const_mul (c t)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun t _ => by rw [integral_const_mul,(g t).pair]

def test (s : Slab n) : CoreTest n :=
  ⟨s.test,product_compact s.f s.compact,fun _ hu => chronological_injective (s.support hu).1⟩

theorem Trace.error (h : Trace L v) (a : ProbeProduct n) (z : Events n) (C : ℝ)
    (hb : ∀ y ∈ tsupport ⇑a.test, ‖v y - v z‖ ≤ C) :
    ‖L (test a.toSlab) - v z‖ ≤ C := by
  have hi : Integrable (fun y => v y * a.test y) := h.integrable (test a.toSlab)
  have hj := a.test.continuous.integrable_of_hasCompactSupport (μ := volume) a.normalized.compact
  have he : (∫ y, v z * a.test y) = v z := by
    rw [integral_const_mul,a.normalized.total,mul_one]
  rw [h.pair]
  change ‖(∫ y, v y * a.test y) - v z‖ ≤ C
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← integral_sub hi (hj.const_mul _)]
  have hm : (∫ y, C * ‖a.test y‖) = C := by rw [integral_const_mul,a.normalized.mass,mul_one]
  refine (norm_integral_le_of_norm_le (hj.norm.const_mul C) ?_).trans_eq hm
  filter_upwards with y
  rw [← sub_mul,norm_mul]
  by_cases hy : a.test y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_right (hb y (subset_tsupport _ hy)) (norm_nonneg _)

def reading (x : Pos n) (L : CoreForm n) (j k : ℕ) :=
  L (test (productAt x j k).toSlab)

theorem Trace.tracks (h : Trace L v) (x : Pos n) : Tracks x v (reading x L) :=
  fun j => around x (F := fun a => L (test a.toSlab))
    (h.analytic _ (chronological_injective x.property.1)) h.error (fun _ => j)


variable (x : Pos n) (h : Regular L) (g : Regular K)

def record (x : Pos n) (L : CoreForm n) (k : ℕ) :=
  cell (width k / 2) (reading x L (direction k) k)

include h g

theorem form_close_iff :
    (∃ C : ℝ, ∀ j : ℕ, ∃ᶠ k in atTop, direction k = j ∧
      ‖reading x L j k - reading x K j k‖ ≤ C * width k) ↔ L = K := by
  constructor
  · rintro ⟨C,t⟩
    obtain ⟨v,hv⟩ := h
    obtain ⟨w,hw⟩ := g
    have he := agree_tracked x hv.analytic hw.analytic (hv.tracks x) (hw.tracks x) t
    apply LinearMap.ext
    intro f
    rw [hv.pair,hw.pair]
    exact congrArg (fun y : Events n → ℂ => ∫ u, y u)
      (Reverse.flat_congr he (includeTest n f))
  rintro rfl
  refine ⟨1,fun j => (returns j).mono fun k hk => ⟨hk,?_⟩⟩
  rw [sub_self,norm_zero,one_mul]
  exact (width_pos k).le

theorem form_code_iff :
    (∀ j, ∃ᶠ k in atTop, direction k = j ∧ record x L k = record x K k) ↔ L = K := by
  constructor
  · intro r
    apply (form_close_iff x h g).mp
    refine ⟨1,fun j => (r j).mono ?_⟩
    rintro k ⟨hk,he⟩
    rw [record,record,hk] at he
    refine ⟨hk,?_⟩
    rw [one_mul]
    exact (close_cell (half_pos (width_pos k)) he).trans_eq (add_halves _)
  rintro rfl j
  exact (returns j).mono fun k hk => ⟨hk,rfl⟩

omit h g in
theorem form_ext (h : Regular L) (g : Regular K) (p : Pos n)
    (a : ∀ s : Slab n, L (test s) = K (test s)) : L = K := by
  apply (form_code_iff p h g).mp
  intro j
  refine (returns j).mono fun k hk => ⟨hk,?_⟩
  rw [record,record,reading,reading,a]

end TensorOS.Scan
