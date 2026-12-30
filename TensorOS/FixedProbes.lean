module

public import TensorOS.LocalPacketGrowth

@[expose] public section

/-!
# One family of real probes with prescribed radii

Each reading is a reflected square. The prescribed supports stay inside
a positive chamber at all resolutions, including the first.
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
open Sampling (LocalTest square square_inside square_compact)
namespace RealDiagonal
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {S : Distributions r} {A : Schwinger r}

def radius (t : Target n) (k : ℕ) := min (spacing t/2) (1 / ((k:ℝ)+1))

lemma radius_pos (t : Target n) (k : ℕ) : 0 < radius t k := by
  have hd : 0 < spacing t := t.property.1
  unfold radius
  positivity

/-- Any fixed choice of unit-mass tests with these support inclusions
is admissible. The choices are common to all fields and theories. -/
structure ProbeFamily where
  f : ∀ {n : ℕ}, Target n → ℕ → Test n
  normalized : ∀ {n : ℕ} (t : Target n) (k : ℕ), Probe (f t k)
  support : ∀ {n : ℕ} (t : Target n) (k : ℕ),
    tsupport ⇑(f t k) ⊆ closedBall (x t) (radius t k)

namespace ProbeFamily

def bump (t : Target n) (k : ℕ) : ContDiffBump (x t) :=
  ⟨radius t k / 2, radius t k, half_pos (radius_pos t k), half_lt_self (radius_pos t k)⟩

/-- One choice uses normalized bumps with inner radius half the outer one. -/
def standard : ProbeFamily where
  f t k := bumpTest (bump t k)
  normalized _ _ := bump_probe _
  support t k := bump_inside (bump t k)

variable (P : ProbeFamily)

lemma near (t : Target n) (k : ℕ) : tsupport ⇑(P.f t k) ⊆ closedBall (x t) (spacing t/2) :=
  (P.support t k).trans (closedBall_subset_closedBall (min_le_left _ _))

def localTest (t : Target n) (k : ℕ) : LocalTest n where
  f := P.f t k
  compact := (P.normalized t k).compact
  inside := fun _ hy =>
    SafeChart.positive (half_pos t.property.1) (safe_near t (P.near t k hy))

def test (t : Target n) (k : ℕ) := square (P.localTest t k)

lemma regular (t : Target n) (k : ℕ) : Probe (P.test t k).val ∧
    tsupport ⇑(P.test t k).val ⊆ chronological (n+n) :=
  ⟨(P.normalized t k).pair (P.normalized t k),square_inside _⟩

def dictionary (n : ℕ) : Set (ZeroTest (n+n)) :=
  Function.uncurry (@test n P) '' (grid n ×ˢ Set.univ)

theorem dictionary_countable (n : ℕ) : (P.dictionary n).Countable :=
  ((countable n).prod Set.countable_univ).image _

lemma concentrates (t : Target n) : Concentrates atTop (P.f t) (x t) := by
  refine ⟨P.normalized t, fun U hU => ?_⟩
  obtain ⟨δ,hδ,he⟩ := nhds_basis_closedBall.mem_iff.mp hU
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hδ)]
    with k hk
  exact (P.support t k).trans ((closedBall_subset_closedBall
    ((min_le_right _ _).trans hk)).trans he)

theorem limit (h : OrderedDensity S A) (i : Fin n → Index r) (t : Target n) :
    Tendsto (fun k => ‖S (joined i i) (P.test t k)‖) atTop (𝓝 (diagonal A i t)) := by
  have hh := ((P.concentrates t).pair (P.concentrates t)).integral (chronological_open _)
    (glue_ordered (inside t) (inside t)) (h.continuous (joined i i))
  refine hh.norm.congr' ?_
  filter_upwards with k
  exact congrArg norm (h.pairing _ (P.test t k) (square_compact _) (square_inside _)).symm

end ProbeFamily

end RealDiagonal

end TensorOS
