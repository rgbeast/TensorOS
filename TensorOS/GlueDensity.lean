module

public import TensorOS.DensityMasks

@[expose] public section

/-!
# Local to global recovery by division on compact supports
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
open scoped ContDiff
namespace Local
open scoped Classical
variable {n : ℕ} {W : Form n} {x : Events n}

def Covered (W : Form n) := ∀ x ∈ chronological n, ∃ a : Mask W, x ∈ a.region

def density (W : Form n) (x : Events n) :=
  if h : ∃ a : Mask W, x ∈ a.region then h.choose.A x / h.choose.χ x else 0

lemma Mask.evaluation (a : Mask W) (hx : x ∈ chronological n) (ha : x ∈ a.region) :
    density W x = a.A x / a.χ x := by
  have h : ∃ b : Mask W, x ∈ b.region := ⟨a,ha⟩
  rw [density,dite_eq_left h]
  exact (div_eq_div_iff (show h.choose.χ x ≠ 0 from h.choose_spec) ha).mpr
    (h.choose.consistent a hx)

theorem Covered.continuous (h : Covered W) : ContinuousOn (density W) (chronological n) := by
  intro x hx
  obtain ⟨a,ha⟩ := h x hx
  have he : ContinuousAt (fun y => a.A y / a.χ y) x :=
    a.cont.continuousAt.div a.smooth.continuous.continuousAt ha
  apply ContinuousAt.continuousWithinAt
  apply he.congr_of_eventuallyEq
  filter_upwards [(chronological_open n).mem_nhds hx,a.isOpen.mem_nhds ha] with y hy ha'
  exact a.evaluation hy ha'

lemma Mask.divide (a : Mask W) (f : Test n) (hf : HasCompactSupport ⇑f)
    (hs : tsupport ⇑f ⊆ a.region) :
    ∃ g : Test n, HasCompactSupport ⇑g ∧ ∀ y, g y = f y * (a.χ y)⁻¹ := by
  let u := fun y => f y * (a.χ y)⁻¹
  have hc : HasCompactSupport u := hf.mul_right
  have hd : ContDiff ℝ ∞ u := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport ⇑f
    · exact f.smooth'.contDiffAt.mul (a.smooth.contDiffAt.inv (hs hx))
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change f y = 0 at hy
    exact show f y * (a.χ y)⁻¹ = 0 by rw [hy,zero_mul]
  exact ⟨hc.toSchwartzMap hd,hc,fun _ => rfl⟩

theorem Covered.pairing (h : Covered W) (f : Test n) (hf : HasCompactSupport ⇑f)
    (hs : tsupport ⇑f ⊆ chronological n) : W f = ∫ x, density W x * f x := by
  obtain ⟨a,ha⟩ := Mask.for_compact (W := W) hf fun x hx => h x (hs hx)
  obtain ⟨g,hg,he⟩ := a.divide f hf ha
  have ht (x) : f x = g x * a.χ x := by
    rw [he]
    by_cases hx : f x = 0
    · simp [hx]
    rw [mul_assoc,inv_mul_cancel₀ (ha (subset_tsupport _ hx)),mul_one]
  rw [a.identity g hg f ht]
  apply integral_congr_ae
  filter_upwards with x
  rw [he]
  by_cases hx : f x = 0
  · simp [hx]
  have hu := subset_tsupport _ hx
  rw [a.evaluation (hs hu) (ha hu),div_eq_mul_inv];ring

end Local

end TensorOS
