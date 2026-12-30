module

public import TensorOS.LaplaceSufficiency
public import TensorOS.WickCharts

@[expose] public section

/-!
# Local determination in a strictly ordered chamber

A window may be arbitrarily small in all spacetime coordinates. It need not
be connected, translation invariant, or invariant under any rotation.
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
open JointVacuum (relative TailSupport ShiftInvariant)
open Forward (carrier complexPhase phase_interior)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {S : Distributions r}
namespace Laplace
variable {f g : ZeroTest n} {p q : RawTest n} {T : JointVacuum.Functional n}

structure Window (n : ℕ) where
  region : Set (Events n)
  isOpen : IsOpen region
  nonempty : region.Nonempty
  ordered : region ⊆ chronological n

namespace Window
variable (V : Window n)

lemma convex (n : ℕ) : Convex ℝ (chronological n) := by
  intro x hx y hy a b ha hb hab i j hij
  change a * x i 0 + b * y i 0 < a * x j 0 + b * y j 0
  rcases ha.eq_or_lt with hz|hp
  · have hb' : 0 < b := by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx hij).le ha)
      (mul_lt_mul_of_pos_left (hy hij) hb')
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx hij) hp)
      (mul_le_mul_of_nonneg_left (hy hij).le hb)

def whole (n : ℕ) : Window n where
  region := chronological n
  isOpen := chronological_open n
  nonempty := by
    refine ⟨fun i _ => i.val,?_⟩
    intro i j hij
    exact Nat.cast_lt.mpr hij
  ordered := Subset.rfl

theorem determine {A B : Events n → ℂ}
    (ha : AnalyticOnNhd ℝ A (chronological n)) (hb : AnalyticOnNhd ℝ B (chronological n))
    (he : ∀ f : ZeroTest n, HasCompactSupport ⇑f.val → tsupport ⇑f.val ⊆ V.region →
      (∫ x, A x * f.val x) = ∫ x, B x * f.val x) : EqOn A B (chronological n) := by
  obtain ⟨x,hx⟩ := V.nonempty
  have hu := recover V.isOpen (fun _ hy => chronological_injective (V.ordered hy))
    (ha.continuousOn.mono V.ordered) (hb.continuousOn.mono V.ordered) he
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (convex n).isPreconnected (V.ordered hx)
    (Filter.eventually_of_mem (V.isOpen.mem_nhds hx) fun _ hy => hu hy)

theorem kernel (T : JointVacuum.Functional n) :
    AnalyticOnNhd ℝ (fun x => Forward.kernel (afterFirst n) T (wick x)) (chronological n) := by
  intro x hx
  have hk : AnalyticAt ℝ (Forward.kernel (afterFirst n) T) (wick x) :=
    (Forward.kernel_analytic _ _ _ (wick_mem.mpr hx)).restrictScalars
  have hw : AnalyticAt ℝ (@wick n) x := by
    have he : @wick n = ⇑(wickMap n).toContinuousLinearMap := funext fun y => (wickMap_apply y).symm
    rw [he]
    exact (wickMap n).toContinuousLinearMap.analyticAt x
  exact hk.comp hw

end Window

/-- Closed-support restrictions and sparse test systems can use the same
extension and density arguments. Determination is required only on real
analytic functions in the ordered chamber. -/
structure Determining (n : ℕ) where
  space : Submodule ℂ (ZeroTest n)
  determine : ∀ {A B : Events n → ℂ},
    AnalyticOnNhd ℝ A (chronological n) → AnalyticOnNhd ℝ B (chronological n) →
    (∀ f : ZeroTest n, HasCompactSupport ⇑f.val → tsupport ⇑f.val ⊆ chronological n →
      f ∈ space → (∫ x, A x * f.val x) = ∫ x, B x * f.val x) → EqOn A B (chronological n)

def Window.system (V : Window n) : Determining n where
  space := inside V.region
  determine ha hb h := V.determine ha hb fun f hc hf => h f hc (hf.trans V.ordered) hf

end Laplace

end TensorOS
