module

public import TensorOS.ChannelShell
public import TensorOS.BasicBoundary
public import TensorOS.FactorialMoments
public import TensorOS.MomentCluster

@[expose] public section

/-!
# Separation of the two growth estimates

A spacetime-constant scalar hierarchy with moments (3n)! satisfies
the basic axioms and factorial growth. It fails the fixed square
factorial estimate on unit shells even though the points lie on the
time axis and their radius need only grow linearly.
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

open Separated Gaps

/-- A compact joint test of mass one in a shell of separation one. -/
lemma unit_probe (n : ℕ) :
    ∃ f : ZeroTest n, Probe f.val ∧
      ∀ y, f.val y ≠ 0 → Shell.EuclideanSep y 1 := by
  let P := ProbeFamily.standard
  let f := P.f (columns n) 0
  have hs : ∀ y ∈ tsupport ⇑f, Spacing y 1 := by
    intro y hy
    have ht : Safe (1/2) (fun j => y j 0) :=
      safe_near (columns n) (P.near (columns n) 0 hy)
    have hu (i j : Fin n) (hij : i < j) : 1 ≤ ‖y i - y j‖ := by
      apply le_trans _ (norm_le_pi_norm _ 0)
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
      exact le_trans (by linarith [ht.2 i j hij] : (1:ℝ) ≤ y j 0 - y i 0) (le_abs_self _)
    refine ⟨one_pos,le_rfl,?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hu i j h
    rw [norm_sub_rev]
    exact hu j i h
  exact ⟨⟨f,flat_off (fun y hy => (hs y hy).clear)⟩,P.normalized (columns n) 0,
    fun y hy => Shell.of_spacing (hs y (subset_tsupport _ hy))⟩

theorem channel_bound (g : ChannelShell (hierarchy m)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → |m n| ≤ C^n * (n.factorial:ℝ)^2 * 2 := by
  obtain ⟨C,p,hc,hg⟩ := g
  refine ⟨C label,hc _,?_⟩
  intro n hn
  obtain ⟨f,hf,hs⟩ := unit_probe n
  have h := hg hn (fun _ => label) one_pos f hf.compact hs
  rw [value,hf.total,mul_one,Complex.norm_real,Real.norm_eq_abs,hf.mass,mul_one] at h
  simpa [one_add_one_eq_two] using h

theorem triple_not_channel : ¬ ChannelShell (hierarchy triple) := by
  intro g
  obtain ⟨C,hC,h⟩ := channel_bound g
  obtain ⟨n,hn,hg⟩ := triple_large C hC
  exact hg.not_ge ((le_abs_self _).trans (h n hn))

theorem triple_not_cluster : ¬ E4 (hierarchy triple) := by
  intro h
  have hb := factor triple_basic h 1 1
  norm_num [triple,Nat.factorial] at hb

/-- The comparison is strict already before either cluster law.
Both the Euclidean and physical growth statements hold here. -/
theorem strict_shell :
    ∃ (S : Distributions rank) (B : ComponentData.Kernels rank),
      Basic S ∧ OriginalGrowth S ∧ ShellGrowth S ∧ ¬ ChannelShell S ∧ ¬ E4 S ∧
      FullBoundary S B ∧ ComponentData.Kinematics B ∧ OutputGrowth B ∧
      ¬ ComponentData.Clustering B := by
  obtain ⟨B,⟨hb,hk,hg⟩,_⟩ := tensor_os_basic triple_basic triple_growth
  exact ⟨hierarchy triple,B,triple_basic,triple_growth,(shell_growth_iff triple_basic).mpr triple_growth,
    triple_not_channel,triple_not_cluster,hb,hk,hg,
    fun c => triple_not_cluster ((hb.cluster_iff triple_basic).mpr c)⟩

end TensorOS.Moment
