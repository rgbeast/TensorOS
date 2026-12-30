module

public import TensorOS.ProbeControl
public import TensorOS.StateGrowth

@[expose] public section

/-!
# Preparing fixed real Euclidean packets for a complex-time target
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
open PositiveClock Sites
variable {z : Fin n → ℂ} (i : Fin n → Index r) (x : Events n) (p : Chart z)

def site (u : ℂ) : Events n := config x (fun k => (p.place u k).re)

def region := site x p '' closedBall 0 1

lemma site_cont : ContinuousOn (site x p) (closedBall 0 1) := by
  have hd : ContinuousOn p.place (closedBall 0 1) :=
    fun u hu => (p.diff u hu).continuousAt.continuousWithinAt
  apply continuousOn_pi.mpr
  intro a
  exact continuousOn_const.add (time_continuous.comp_continuousOn
    (Complex.continuous_re.comp_continuousOn ((continuous_apply a).comp_continuousOn hd)))

lemma region_compact : IsCompact (region x p) :=
  (isCompact_closedBall _ _).image_of_continuousOn (site_cont x p)

lemma region_inside : region x p ⊆ positiveTimes n := by
  rintro _ ⟨u,hu,rfl⟩
  exact positiveConfig (p.contained u hu) x

lemma site_mem (j : ℕ) : site x p (Hardy.a j) ∈ region x p :=
  ⟨_,ball_subset_closedBall (Newton.a_mem j),rfl⟩

def source (N j : ℕ) : Spot (site x p (Hardy.a j)) (DiskGram.scale p.stop N) :=
  spot (region_inside x p (site_mem x p j)) (DiskGram.scale_pos _ _)

def probesAt (N j : ℕ) : LocalTest n := (source x p N j).toLocalTest

/-- One joint test per integer. All supports are real and in the strictly
positive ordered chamber. The definition has no distribution argument. -/
def experiment (N : ℕ) : LocalTest n :=
  mix (probesAt x p N) (DiskGram.coefficient p.stop N) N

def reading (S : Distributions r) (N : ℕ) :=
  let a := LocalTest.packet i (experiment x p N)
  (reflectedForm S a a).re

def entries (S : Distributions r) (N j k : ℕ) :=
  reflectedForm S (LocalTest.packet i (probesAt x p N j)) (LocalTest.packet i (probesAt x p N k))

theorem reading_eq (S : Distributions r) (N : ℕ) :
    reading i x p S N = (DiskGram.quadratic (entries i x p S N) p.stop N).re :=
  congrArg Complex.re (mix_gram S i (probesAt x p N) p.stop N)

theorem error (h : OrderedDensity S A) (et : E1 S) (e : E2 S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ j k,
      ‖entries i x p S N j k - ⟪nodes i x p e j,nodes i x p e k⟫_ℂ‖ ≤
        C*DiskGram.scale p.stop N := by
  obtain ⟨ε,he,C,hb⟩ := uniform_entries h et e i (region_compact x p) (region_inside x p)
  refine ⟨C,C.property,?_⟩
  filter_upwards [(DiskGram.scale_zero p.stop).eventually (ge_mem_nhds he)] with N hN j k
  unfold nodes
  rw [e.point_inner h]
  exact hb (site_mem x p j) (site_mem x p k) (DiskGram.scale_pos _ _) hN
    (source x p N j) (source x p N k)

end Sampling

end TensorOS
