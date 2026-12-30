module

public import TensorOS.SparseRays

@[expose] public section

/-!
# A fixed array of normalized packets converging to a single configuration

The ray endpoints range over a countable dense set. Jointly in the two
indices, the supports eventually lie inside any neighborhood of the center.
The construction depends only on the dimension and the chosen center.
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
open scoped NNReal
variable {n : ℕ}
namespace Laplace.Germ

open TopologicalSpace

abbrev Chamber (n : ℕ) := ↥(chronological n)

theorem targets_exist (n : ℕ) : ∃ d : ℕ → Chamber n, DenseRange d := by
  let : Nonempty (Chamber n) := Set.nonempty_coe_sort.mpr (Window.whole n).nonempty
  exact ⟨denseSeq _,denseRange_denseSeq _⟩

def target (n : ℕ) := (targets_exist n).choose

variable (x : Chamber n)

def step (j k : ℕ) : ℝ :=
  1 / (((j:ℝ)+k+1)*(1+‖(target n j).val-x.val‖))

lemma pos (j k : ℕ) : 0 < step x j k := by unfold step; positivity

lemma small (j k : ℕ) : step x j k ≤ 1 / ((k:ℝ)+1) := by
  unfold step
  gcongr
  nlinarith [norm_nonneg ((target n j).val - x.val),
    mul_nonneg (show 0 ≤ (j:ℝ)+k+1 by positivity) (norm_nonneg ((target n j).val-x.val))]

lemma le_one (j k : ℕ) : step x j k ≤ 1 :=
  (small x j k).trans (div_le_self zero_le_one (by simp))

lemma tendsto (j : ℕ) : Tendsto (step x j) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (pos x j k).le) (small x j)

def center (j k : ℕ) := ray x.val (target n j).val (step x j k)

lemma ordered (j k : ℕ) : center x j k ∈ chronological n :=
  on_segment x.property (target n j).property ⟨(pos x j k).le,le_one x j k⟩

theorem exists_probe (j k : ℕ) :
    ∃ f : ZeroTest n, Probe f.val ∧ tsupport ⇑f.val ⊆ chronological n ∧
      tsupport ⇑f.val ⊆ closedBall (center x j k) (step x j k ^ (k+1)) := by
  obtain ⟨g,hg,ho⟩ := probes ((chronological_open _).mem_nhds (ordered x j k))
  obtain ⟨m,hm⟩ := (hg.shrink _ (closedBall_mem_nhds _ (pow_pos (pos x j k) (k+1)))).exists
  exact ⟨⟨g m,flat_off fun _ hv => chronological_injective (ho m hv)⟩,hg.probe m,ho m,hm⟩

def test (j k : ℕ) : ZeroTest n := (exists_probe x j k).choose

theorem probe (j k : ℕ) : Probe (test x j k).val :=
  (exists_probe x j k).choose_spec.1

theorem support (j k : ℕ) : tsupport ⇑(test x j k).val ⊆ chronological n :=
  (exists_probe x j k).choose_spec.2.1

theorem close (j k : ℕ) :
    tsupport ⇑(test x j k).val ⊆ closedBall (center x j k) (step x j k ^ (k+1)) :=
  (exists_probe x j k).choose_spec.2.2

lemma distance (j k : ℕ) : dist (center x j k) x.val = step x j k * ‖(target n j).val-x.val‖ := by
  simp [center,ray,dist_eq_norm,norm_smul,Real.norm_of_nonneg (pos x j k).le]

theorem radius (j k : ℕ) :
    tsupport ⇑(test x j k).val ⊆ closedBall x.val (1 / ((j:ℝ)+k+1)) := by
  intro y hy
  rw [mem_closedBall]
  refine (dist_triangle y (center x j k) x.val).trans ?_
  rw [distance]
  have hh : dist y (center x j k) ≤ step x j k :=
    (mem_closedBall.mp (close x j k hy)).trans (pow_le_of_le_one (pos x j k).le
      (le_one x j k) (by omega))
  refine (add_le_add_left hh _).trans_eq ?_
  unfold step
  field_simp

theorem shrink {U : Set (Events n)} (hu : U ∈ 𝓝 x.val) :
    ∃ N : ℕ, ∀ j k, N ≤ j+k → tsupport ⇑(test x j k).val ⊆ U := by
  obtain ⟨δ,hδ,hs⟩ := nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hδ))
  refine ⟨N,fun j k hk => (radius x j k).trans ((closedBall_subset_closedBall ?_).trans hs)⟩
  simpa only [Nat.cast_add] using hN (j+k) hk

end Laplace.Germ

end TensorOS
