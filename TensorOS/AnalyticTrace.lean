module

public import TensorOS.FullPairing

@[expose] public section

/-!
# Real analyticity and uniqueness on the extended domain

All statements include equal times at distinct spatial positions.
No value at coincidence is determined by these tests.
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
open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F H : AnalyticData.Family r} {B : ComponentData.Kernels r}
variable {x : Events n} {z : ComplexPoints n}

theorem Separated.rotated_unique {f g : ComplexPoints n → ℂ}
    (hf : DifferentiableOn ℂ f (rotated n)) (hg : DifferentiableOn ℂ g (rotated n))
    (he : ∀ x : Events n, Injective x → f (wick x) = g (wick x)) :
    EqOn f g (rotated n) := by
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  exact p.intersection_unique p (hf.mono (inter_subset_left.trans p.subset))
    (hg.mono (inter_subset_left.trans p.subset)) (fun x hx => he x (p.clear hx.1)) ⟨hp,hp⟩

namespace WickPair

theorem real_analytic (h : WickPair S F) (i : Fin n → Index r) :
    AnalyticOnNhd ℝ (euclideanTrace F i) (clear n) := by
  intro x hx
  have hc : AnalyticAt ℂ (F i) (wick x) :=
    h.analytic i (wick x) (wick_rotated.mpr hx)
  have hh : AnalyticAt ℝ (F i) (wick x) := hc.restrictScalars
  have hw : AnalyticAt ℝ (@wick n) x := by
    have hu : @wick n = ⇑(wickMap n).toContinuousLinearMap := funext fun y => (wickMap_apply y).symm
    rw [hu]
    exact (wickMap n).toContinuousLinearMap.analyticAt x
  exact (analyticAt_const (v := factors i)).mul (hh.comp hw)

theorem trace_unique (h : WickPair S F) (k : WickPair S H) (i : Fin n → Index r) :
    EqOn (euclideanTrace F i) (euclideanTrace H i) (clear n) :=
  TensorOS.recover (clear_open n) (fun _ hx => hx) (h.moderate i).continuous
    (k.moderate i).continuous fun f _ _ => (h.pair i f).symm.trans (k.pair i f)

/-- Uniqueness throughout the complex domain. -/
theorem unique (h : WickPair S F) (k : WickPair S H) (i : Fin n → Index r) :
    EqOn (F i) (H i) (rotated n) :=
  rotated_unique (h.analytic i).differentiableOn (k.analytic i).differentiableOn
    fun _ hx => mul_left_cancel₀ (factors_ne i) (h.trace_unique k i hx)

lemma ordered (h : WickPair S F) : Matches S F := fun i f _ _ => h.pair i f

lemma holomorphic (h : WickPair S F) : Holomorphic F :=
  fun i => (h.analytic i).differentiableOn.mono (tube_subset _)

end WickPair

end TensorOS
