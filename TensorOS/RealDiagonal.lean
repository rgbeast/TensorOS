module

public import TensorOS.ReflectedCriterion
public import TensorOS.FixedExperiments

@[expose] public section

/-!
# A countable dictionary of normalized real probes for the quantitative theorem

Each measurement uses one normalized packet and its reflection. The
measurement requires neither extrapolation coefficients nor complex-time
targets. The dictionary is independent of the species and the data.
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
open Gaps Local Sites
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {T : Set Tag} {R δ : ℝ} {S : Distributions r} {A : Schwinger r}

open Sampling (LocalTest square square_compact square_inside)
namespace RealDiagonal

abbrev Target (n : ℕ) := {t : Events n × ℝ // 0 < t.2 ∧ t.2 ≤ 1 ∧
    Safe t.2 (fun j => t.1 j 0)}

def x (t : Target n) := t.val.1
def spacing (t : Target n) := t.val.2

lemma inside (t : Target n) : x t ∈ positiveTimes n := by
  have := positive t.property.1 (x t) t.property.2.2
  rwa [show config (x t) (fun j => t.val.1 j 0) = x t from config_original _] at this

def grid (n : ℕ) := (TopologicalSpace.exists_countable_dense (Target n)).choose

lemma countable (n : ℕ) : (grid n).Countable :=
  (TopologicalSpace.exists_countable_dense (Target n)).choose_spec.1

lemma dense (n : ℕ) : Dense (grid n) :=
  (TopologicalSpace.exists_countable_dense (Target n)).choose_spec.2

def sequence (t : Target n) := (probes ((positiveTimes_open n).mem_nhds (inside t))).choose

lemma concentrates (t : Target n) : Concentrates atTop (sequence t) (x t) :=
  (probes ((positiveTimes_open n).mem_nhds (inside t))).choose_spec.1

def packet (t : Target n) (k : ℕ) : LocalTest n :=
  ⟨sequence t k,((concentrates t).probe k).compact,
    (probes ((positiveTimes_open n).mem_nhds (inside t))).choose_spec.2 k⟩

def test (t : Target n) (k : ℕ) := square (packet t k)

theorem regular (t : Target n) (k : ℕ) : Probe (test t k).val ∧
    tsupport ⇑(test t k).val ⊆ chronological (n+n) :=
  ⟨((concentrates t).probe k).pair ((concentrates t).probe k),square_inside _⟩

def diagonal (A : Schwinger r) (i : Fin n → Index r) (t : Target n) :=
  ‖A (joined i i) (glue (x t) (x t))‖

theorem limit (h : OrderedDensity S A) (i : Fin n → Index r) (t : Target n) :
    Tendsto (fun k => ‖S (joined i i) (test t k)‖) atTop (𝓝 (diagonal A i t)) := by
  have hh := ((concentrates t).pair (concentrates t)).integral (chronological_open _)
    (glue_ordered (inside t) (inside t)) (h.continuous (joined i i))
  refine hh.norm.congr' ?_
  filter_upwards with k
  exact congrArg norm (h.pairing _ (test t k) (square_compact _) (square_inside _)).symm

def budget (t : Target n) := n*size ‖x t‖ (spacing t)

lemma budget_pos (t : Target n) (hn : 0 < n) : 0 < budget t :=
  mul_pos (by positivity) (zero_lt_one.trans_le (size_one (norm_nonneg _) t.property.1))

lemma continuous_budget (n : ℕ) : Continuous (@budget n) := by
  have hd : Continuous (@spacing n) := continuous_subtype_val.snd
  have hi := hd.inv₀ (fun t => t.property.1.ne')
  have hx : Continuous (@x n) := continuous_subtype_val.fst
  exact continuous_const.mul ((continuous_const.add hx.norm).add hi)

lemma continuous_diagonal (h : OrderedDensity S A) (i : Fin n → Index r) :
    Continuous (diagonal A i) := by
  have hx : Continuous (@x n) := continuous_subtype_val.fst
  have hr : Continuous (fun t : Target n => reflect ∘ x t) := continuous_pi fun j =>
    reflect.continuous.comp ((continuous_apply j).comp hx)
  have hg : Continuous (fun t : Target n => glue (x t) (x t)) := PositiveClock.join_cont hr hx
  exact ((h.continuous _).comp_continuous hg (fun t => glue_ordered (inside t) (inside t))).norm

end RealDiagonal

end TensorOS
