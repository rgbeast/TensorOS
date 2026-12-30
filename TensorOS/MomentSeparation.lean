module

public import TensorOS.MomentCluster
public import TensorOS.MomentMatching
public import TensorOS.GrowthScores

@[expose] public section

/-!
# Exact agreement at arbitrary finite orders cannot test factorial growth

The hierarchies satisfy normalization, E1, E2 and E3, and even the
per-word restriction bound. The example deliberately omits E4.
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

namespace TensorOS.Moment
open MeasureTheory
open Scalar (rank label)
open RealDiagonal
variable {m r : ℕ → ℝ} {n : ℕ}

open RealDiagonal.Mesh

def Agree (S D : Distributions rank) (N : ℕ) : Prop :=
  ∀ n ≤ N, ∀ i : Fin n → Index rank, S i = D i

/-- The two systems agree as functionals on the full flat test spaces,
including length zero. The orders tested can be chosen in advance. -/
theorem finite_orders (N : ℕ) :
    ∃ S D : Distributions rank, Basic S ∧ Basic D ∧ LaplaceBound S ∧ LaplaceBound D ∧
      Agree S D N ∧ OriginalGrowth S ∧ ¬ OriginalGrowth D ∧ ¬ E4 D := by
  obtain ⟨m,r,hm,hr,hm₀,hr₀,ha,hb,z,hz,hf⟩ := match_prefix N
  have a : Basic (hierarchy m) := basic hm hm₀
  have b : Basic (hierarchy r) := basic hr hr₀
  have hd : ¬ OriginalGrowth (hierarchy r) := fun g => no_power hz hf ((power_iff b).mp g)
  refine ⟨@hierarchy m, @hierarchy r, a, b, laplace m, laplace r, ?_, ?_, hd,
    fun e => hd (cluster_growth b hr₀ e)⟩
  · intro n hn i
    apply ContinuousLinearMap.ext
    intro f
    rw [value,value,ha n hn]
  · apply (power_iff a).mpr
    refine ⟨((N+1:ℕ):ℝ),0,by positivity,?_⟩
    intro n _
    rw [abs_of_nonneg (hb _).1, pow_zero, mul_one]
    exact (hb _).2

variable {S D : Distributions rank} {N k : ℕ}

theorem Agree.digits (h : Agree S D (N+1+(N+1))) (P : ProbeFamily) (cap : ℕ → ℕ)
    (T : Set Unit) (hk : k ≤ N) (e : Entry rank) (he : e ∈ entries rank T k) :
    digit P S cap k e = digit P D cap k e := by
  have hn : e.1 ≤ k+1 := he.1.2
  apply Fin.ext
  simp only [digit, readings]
  exact congrArg (fun v : ZeroTest (e.1+e.1) →L[ℂ] ℂ =>
    min ⌊‖v (P.test e.2.2 k)‖⌋₊ (cap k)) (h (e.1+e.1) (by omega) (joined e.2.1 e.2.1))

theorem Agree.scores (h : Agree S D (N+1+(N+1))) (P : ProbeFamily) (cap : ℕ → ℕ)
    (T : Set Unit) (hk : k ≤ N) :
    growthScore P S cap T k = growthScore P D cap T k := by
  unfold growthScore
  apply le_antisymm
  · exact score_stable (b := 0) fun e he => le_of_eq (congrArg Fin.val (h.digits P cap T hk e he))
  · exact score_stable (b := 0) fun e he => le_of_eq (congrArg Fin.val (h.digits P cap T hk e he).symm)

/-- Even the exact functionals defining the first N+1 levels are
insufficient in the basic class. Both sides satisfy the coherent tests. -/
theorem finite_levels (N : ℕ) :
    ∃ S D : Distributions rank, Basic S ∧ Basic D ∧ SampleBound S ∧ SampleBound D ∧
      OriginalGrowth S ∧ ¬ OriginalGrowth D ∧ ¬ E4 D ∧
      ∀ (P : ProbeFamily) (cap : ℕ → ℕ) (T : Set Unit) (k : ℕ), k ≤ N →
        (∀ e ∈ entries rank T k, digit P S cap k e = digit P D cap k e) ∧
         growthScore P S cap T k = growthScore P D cap T k := by
  obtain ⟨S,D,a,b,s,d,h,hg,hn,he⟩ := finite_orders (N+1+(N+1))
  exact ⟨@S,@D,a,b,(sample_iff_laplace a.normalized a.invariance a.positive).mpr s,
    (sample_iff_laplace b.normalized b.invariance b.positive).mpr d,hg,hn,he,
    fun P cap T _ hk => ⟨h.digits P cap T hk,h.scores P cap T hk⟩⟩

end TensorOS.Moment
