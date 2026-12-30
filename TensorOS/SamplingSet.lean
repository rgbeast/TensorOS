module

public import TensorOS.ReadingLimit

@[expose] public section

/-!
# A common countable set of targets, independent of the Schwinger hierarchy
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
namespace Sampling
open Metric
open MeasureTheory
open scoped InnerProductSpace NNReal
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {n m : ℕ} {x : Events n} {y : Events m} {δ : ℝ}
open PositiveClock Chronos

abbrev Parameters (n : ℕ) := Events (n+1) × (Fin (n+1) → ℂ) × ℝ

def anchored (p : Parameters n) :=
  p.1 0 = 0 ∧ (∀ j, p.1 j 0 = 0) ∧ p.2.1 0 = 1 ∧
    0 < p.2.2 ∧ p.2.2 ≤ 1 ∧ Margin p.2.2 p.2.1

abbrev Target (n : ℕ) := {p : Parameters n // anchored p}

namespace Target

def space (t : Target n) := t.val.1
def times (t : Target n) := t.val.2.1
def spacing (t : Target n) := t.val.2.2
def budget (t : Target n) := weight (spacing t) (space t) (times t)

theorem inside (t : Target n) : times t ∈ window (n+1) := by
  obtain ⟨_,_,hz,hd,_,hm⟩ := t.property
  exact ⟨margin_mem hd hm,fun j => zero_lt_one.trans_le (first_lower hz hd hm j)⟩

def path (t : Target n) : Chart (times t) := Classical.choice (chart (inside t))

lemma cost_one (t : Target n) : 1 ≤ budget t := weight_one t.property.2.2.2.1

lemma continuous_budget (n : ℕ) : Continuous (@budget n) := by
  have hd : Continuous (@spacing n) := by unfold spacing;fun_prop
  have hi := hd.inv₀ (fun p => (show 0 < spacing p from p.property.2.2.2.1).ne')
  exact (show Continuous (fun p : Target n => 1+‖space p‖+‖times p‖) by
    unfold space times; fun_prop).add hi

def measureAt (e : E2 S) (i : Fin (n+1) → Index r) (t : Target n) :=
  ‖ket i (space t) e (times t)‖^2

lemma continuous_value (h : OrderedDensity S A) (et : E1 S) (e : E2 S)
    (i : Fin (n+1) → Index r) : Continuous (measureAt e i) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hc : Continuous (fun t : Target n => (space t,times t)) := by
    unfold space times
    fun_prop
  exact ((state_continuous i _ h et.translation e (inside t)).comp
    (f := fun t => (space t,times t)) hc.continuousAt).norm.pow 2

lemma dense_bound {E : Set (Target n)} (hd : Dense E)
    (h : OrderedDensity S A) (et : E1 S) (e : E2 S) (i : Fin (n+1) → Index r)
    {C : ℝ} {N : ℕ} (hb : ∀ t ∈ E, measureAt e i t ≤ C * budget t ^ N) :
    ∀ t, measureAt e i t ≤ C * budget t ^ N := by
  have hc := isClosed_le (continuous_value h et e i)
    (continuous_const.mul ((continuous_budget n).pow N)) (g := fun t => C * budget t ^ N)
  exact fun t => closure_minimal (fun t ht => hb t ht) hc (hd t)

end Target

def grid (n : ℕ) := (TopologicalSpace.exists_countable_dense (Target n)).choose

theorem countable (n : ℕ) : (grid n).Countable :=
  (TopologicalSpace.exists_countable_dense (Target n)).choose_spec.1

theorem dense (n : ℕ) : Dense (grid n) :=
  (TopologicalSpace.exists_countable_dense (Target n)).choose_spec.2

end Sampling

end TensorOS
