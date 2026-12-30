module

public import TensorOS.FixedExperiments

@[expose] public section

/-!
# An exact, purely Euclidean growth criterion on countable real tests

Each species word has its own pair of integers. Only real configurations,
an even number of insertions and a single reflected self-pair of a smooth
compact test enter any given inequality. The cutoff threshold may depend
on the target.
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
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
open PositiveClock Sampling
open ComponentData (Kernels WightmanAxioms)
variable {S : Distributions r}

def SampleBound (S : Distributions r) : Prop :=
  ∀ {n : ℕ} (i : Fin (n+1) → Index r), ∃ C N : ℕ, ∀ t ∈ grid n, ∀ᶠ k in atTop,
    ‖S (joined i i) (Sampling.test t k)‖ ≤ ((C:ℝ)+1) * Target.budget t ^ N

theorem sample_iff_state (u : Normalized S) (et : E1 S) (p : E2 S) :
    SampleBound S ↔ StateBound p := by
  have h := p.ordered u et
  constructor
  · intro g n i
    obtain ⟨C,N,hb⟩ := g i
    refine ⟨C+1,N,by positivity,fun x hx ha z hz δ hd hu hm => ?_⟩
    let t : Target n := ⟨(x,z,δ),hx,ha,hz,hd,hu,hm⟩
    have hh : ∀ s ∈ grid n,
        Target.measureAt p i s ≤ ((C:ℝ)+1)*Target.budget s^N :=
      fun s hs => le_of_tendsto (test_limit h et p i s) (hb s hs)
    exact Target.dense_bound (dense n) h et p i hh t
  · intro g n i
    obtain ⟨C,N,_,hb⟩ := g i
    obtain ⟨D,hD⟩ := exists_nat_gt C
    refine ⟨D,N,fun t _ => ?_⟩
    have ha : Target.measureAt p i t ≤ C * Target.budget t ^ N := by
      obtain ⟨hx,hs,hz,hd,hu,hm⟩ := t.property
      exact hb _ hx hs _ hz _ hd hu hm
    have ht := ha.trans_lt (mul_lt_mul_of_pos_right (hD.trans (lt_add_one _))
      (pow_pos (zero_lt_one.trans_le (Target.cost_one t)) N))
    exact (test_limit h et p i t).eventually (ge_mem_nhds ht)

theorem sample_iff_temporal (u : Normalized S) (et : E1 S) (p : E2 S) :
    SampleBound S ↔ TemporalBound S :=
  (sample_iff_state u et p).trans (state_iff u et p)

theorem sample_iff_laplace (u : Normalized S) (et : E1 S) (p : E2 S) :
    SampleBound S ↔ LaplaceBound S :=
  (sample_iff_temporal u et p).trans (temporal_iff_laplace u et p)

theorem OSGrowth.sample (g : OSGrowth S) (u : Normalized S) (et : E1 S) (p : E2 S) :
    SampleBound S :=
  (sample_iff_laplace u et p).mpr (g.laplace u et p)

/-- A two-sided range test. The Euclidean side uses only evaluations
on the prescribed compact real tests beyond the axioms. -/
theorem sample_correspondence :
    (Euclidean S ∧ SampleBound S) ↔ ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B :=
  (and_congr_right (fun h : Euclidean S =>
    sample_iff_temporal h.normalized h.invariance h.positive)).trans temporal_correspondence

end TensorOS
