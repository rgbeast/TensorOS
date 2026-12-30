module

public import TensorOS.ScaleEquation

@[expose] public section

/-!
# From an infinitesimal Euclidean rotation to a complex time slice

At the imaginary parameter z = iq the scale is q. On the real
axis it is −iz. The open set needed by the identity theorem can
shrink with the test and the time gap.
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
open MeasureTheory JointVacuum
open Boost
open Complex (I)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
  {B : ComponentData.Kernels r} {f : Test n} {u : Times n} {d : Axis}
namespace Ward

lemma axis_limit {F : ℂ → ℂ} {V : Set ℂ} (ho : IsOpen V)
    (hf : DifferentiableOn ℂ F V) (hv : ∀ s : ℝ, (s:ℂ) ∈ V)
    (he : ∀ᶠ s : ℝ in 𝓝[>] 0, F (s*I) = 0) : F 1 = 0 := by
  have ht : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using! (Complex.continuous_ofReal.mul (continuous_const (y := I))).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
  have ha : (0:ℂ) ∈ closure ({z | F z = 0} \ {0}) := by
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,he] with s hs h
    exact ⟨h,mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs)) Complex.I_ne_zero⟩
  have h := (hf.analyticOnNhd ho).mono (range_subset_iff.mpr hv)
  exact h.eqOn_of_preconnected_of_mem_closure
    (analyticOnNhd_const (v := 0)) (isPreconnected_range Complex.continuous_ofReal)
    ⟨0,Complex.ofReal_zero⟩ ha ⟨1,Complex.ofReal_one⟩

def defect (G : Chronos.Family r) (u : Times n) (i : Fin n → Index r) (d : Axis)
    (f : Test n) (z : ℂ) :=
  probe (G i) u (Flow.rate (vertical d n) f) z -
    (-z*I)^2 * probe (G i) u (Flow.rate (horizontal d n) f) z -
    (-z*I) * probe (G i) u (shift (drift d n u) f) z -
    (-z*I) * ∑ j : Indices i, coefficient d i j * probe (G (reindex i j)) u f z

theorem defect_diff (hg : ∀ {m : ℕ} (i : Fin m → Index r), Chronos.Continues (A i) (G i))
    (u : Times n) (i : Fin n → Index r) (d : Axis) (hc : HasCompactSupport ⇑f) :
    DifferentiableOn ℂ (defect G u i d f) (safe u (tsupport ⇑f)) := by
  have hq : DifferentiableOn ℂ (fun z => -z*I) (safe u (tsupport ⇑f)) :=
    (differentiable_id.neg.mul_const I).differentiableOn
  have hv := probe_diff (hg i) hc (Flow.rate_support (vertical d n) f) u
  have hh := probe_diff (hg i) hc (Flow.rate_support (horizontal d n) f) u
  have hs := probe_diff (hg i) hc (shift_support (drift d n u) f) u
  have he : DifferentiableOn ℂ
      (fun z => ∑ j : Indices i, coefficient d i j * probe (G (reindex i j)) u f z)
      (safe u (tsupport ⇑f)) :=
    DifferentiableOn.fun_sum fun j _ =>
      (probe_diff (hg (reindex i j)) hc (Subset.refl _) u).const_mul _
  exact ((hv.sub ((hq.pow 2).mul hh)).sub (hq.mul hs)).sub (hq.mul he)

theorem continued (e : E1 S) (ha : OrderedDensity S A)
    (hg : ∀ {m : ℕ} (i : Fin m → Index r), Chronos.Continues (A i) (G i))
    (hu : StrictMono u) (i : Fin n → Index r) (d : Axis) (hc : HasCompactSupport ⇑f) :
    probe (G i) u (Flow.rate (vertical d n) f) 1 +
      probe (G i) u (Flow.rate (horizontal d n) f) 1 =
      -I * (∑ j : Indices i, coefficient d i j * probe (G (reindex i j)) u f 1) -
      I * probe (G i) u (shift (drift d n u) f) 1 := by
  have ho := safe_open u hc
  have ht : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝[>] 0) (𝓝 (↑(0:ℝ):ℂ)) := by
    simpa [ContinuousWithinAt] using! (Complex.continuous_ofReal.mul (continuous_const (y := I))).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
  have hz : defect G u i d f 1 = 0 := by
    apply axis_limit ho (defect_diff hg u i d hc) (real_safe hu _)
    filter_upwards [self_mem_nhdsWithin,ht.eventually (ho.eventually_mem (real_safe hu _ 0))]
      with q hq h
    rw [defect,neg_mul,mul_assoc _ I I,Complex.I_mul_I,mul_neg_one,neg_neg,
      rescaled e ha hg i d hc h (ne_of_gt hq),sub_self]
  rw [defect,neg_one_mul,neg_sq,Complex.I_sq] at hz
  linear_combination hz

end Ward

end TensorOS
