module

public import TensorOS.Complexification
public import TensorOS.SeveralVariables

@[expose] public section

/-!
# Joint real analyticity from bounded holomorphic slices along a finite spanning family
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Cross
open Metric
open Complex (I)
variable {C R B L : ℝ} {z : ℂ}
variable {ι : Type} [Fintype ι] {x : ι → ℝ} {w : ι → ℂ}
open Newton (asComplex disk)
open scoped Classical
variable {f : (ι → ℝ) → ℂ} {i : ι} {s : Finset ι} {F : (ι → ℝ) → (ι → ℂ) → ℂ}

def realMap (ι : Type) : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem Axes.analytic (a : Axes f L B) : AnalyticAt ℝ f 0 := by
  obtain ⟨H,R,hR,hd,he⟩ := a.extension
  have hz : realMap ι 0 ∈ ball (0:ι → ℂ) R := by rw [map_zero]; exact mem_ball_self hR
  have ha : AnalyticAt ℝ H (realMap ι 0) := (SCV.analytic isOpen_ball hd _ hz).restrictScalars
  apply (ha.comp ((realMap ι).analyticAt 0)).congr
  filter_upwards [ball_mem_nhds (0:ι → ℝ) hR] with u hu
  exact he u (mem_ball_zero_iff.mp hu)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → ℂ} {y : X}

/-- The spanning map may have redundant directions. A continuous linear right
inverse gives the analytic restriction back to the original real space. -/
theorem analytic_of_axes (D : (ι → ℝ) →L[ℝ] X) (P : X →L[ℝ] (ι → ℝ))
    (hp : ∀ x, D (P x) = x) (a : Axes (fun t => g (y + D t)) L B) :
    AnalyticAt ℝ g y := by
  let q := fun z => P (z-y)
  have hq : AnalyticAt ℝ q y := (P.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hh : AnalyticAt ℝ (fun t => g (y + D t)) (q y) := by simpa [q] using a.analytic
  convert hh.comp hq using 1
  funext z
  simp [q,hp]

end Cross

end TensorOS
