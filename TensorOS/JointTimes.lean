module

public import TensorOS.NewtonTrace

@[expose] public section

/-!
# Simultaneous continuation of real time gaps

The hypotheses are formulated entirely in real variables. In
particular, the growth input controls only values on real sample
configurations of reflected words. The constants below are explicit.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Metric Finset
open scoped Classical
variable {I ι : Type} {K : PairKernel I} {E : Ensemble} {A : ℝ} {b d n : ℕ}
    {g : (ι → ℝ) → ℂ}

def AxisRealization (K : PairKernel I) (g : (ι → ℝ) → ℂ) : Prop :=
  ∀ i x, positive x → ∃ p q c, ∀ t : ℝ, 0 < t → g (update x i t) = c * K p q t

theorem AxisRealization.branches (ha : AxisRealization K g) (h : ReflectionKernel K) :
    OneAtATime g := by
  intro i x hx
  obtain ⟨p,q,c,he⟩ := ha i x hx
  refine ⟨_,(h.holomorphic p q).const_mul c,fun t ht => ?_⟩
  rw [he t ht,h.real p q ht]

def factor (d : ℕ) (z : ℂ) :=
  2 * (d.factorial:ℝ) * (2 + (1+‖z‖)^2/z.re)^(d+1)

variable [Fintype ι]

def joint (g : (ι → ℝ) → ℂ) := extend (gridValues g)

structure JointBranch (g : (ι → ℝ) → ℂ) (G : (ι → ℂ) → ℂ) (C : ℝ) (d : ℕ) : Prop where
  holomorphic : DifferentiableOn ℂ G (times ι)
  trace : ∀ x, positive x → G (asComplex x) = g x
  bound : ∀ z ∈ times ι, ‖G z‖ ≤ C * ∏ i, factor d (z i)

theorem Growth.bound {f : (ι → ℕ) → ℂ} {C : ℝ} (h : Growth f C d)
    (z : ι → ℂ) (hz : z ∈ times ι) : ‖extend f z‖ ≤ C * ∏ i, factor d (z i) := by
  let r := fun i => decay ‖coord (z i)‖
  have hr (i) : 1/2 ≤ r i := by unfold r decay; linarith [norm_nonneg (coord (z i))]
  have hp (i) : 0 ≤ r i := by linarith [hr i]
  have ht (i) : r i < 1 := (Hardy.decay_mem (norm_nonneg _) (mem_ball_zero_iff.mp (coord_mem (hz i)))).2
  have hu := majorant_summable h.1 hp ht d
  have he (m) : ‖term f m (coord ∘ z)‖ ≤ majorant C d r m :=
    term_bound h ht (fun _ => le_rfl) m
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) he hu
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum he hu).trans
  apply (majorant_tsum h.1 hp ht d).trans
  apply mul_le_mul_of_nonneg_left _ h.1
  have hv (i) : 0 < 1-r i := sub_pos.mpr (ht i)
  apply Finset.prod_le_prod₀
  · intro i _
    have := hv i
    unfold envelope
    positivity
  intro i _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr (hv i).le) (avoid_boundary (hz i)) _) (by positivity)

theorem joint_branch (h : ReflectionKernel K) (hc : ClosedUnderCuts K E) (hb : RealBound E A b)
    (he : E ι n (gridValues g)) (ha : AxisRealization K g) :
    JointBranch g (joint g)
      (Balance.constant A b n (Fintype.card ι) * 6^Balance.degree b n (Fintype.card ι))
      (Balance.degree b n (Fintype.card ι)) := by
  have hg := hc.growth h hb he
  exact ⟨hg.holomorphic,(ha.branches h).trace hg,hg.bound⟩

lemma free_complex {G H : (ι → ℂ) → ℂ} (hg : DifferentiableOn ℂ G (times ι))
    (hh : DifferentiableOn ℂ H (times ι))
    (he : ∀ j : ι → ℕ, G (asComplex (sample ∘ j)) = H (asComplex (sample ∘ j))) (s : Finset ι) :
    ∀ x ∈ times ι, (∀ i ∉ s, ∃ k, x i = sample k) → G x = H x := by
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hs
    choose j hj using fun i => hs i (notMem_empty _)
    rw [show x = asComplex (sample ∘ j) from funext hj]
    exact he j
  | insert i s _ ih =>
    intro x hx hs
    have hu := hg.comp (update_diff x i).differentiableOn (update_times _ hx i)
    have hv := hh.comp (update_diff x i).differentiableOn (update_times _ hx i)
    have hd : ∀ k, (G ∘ update x i) (sample k) = (H ∘ update x i) (sample k) := by
      intro k
      apply ih _ (update_times _ hx i (right_real.mpr (sample_pos k)))
      intro j hj
      by_cases h : j = i
      · exact ⟨k,by simp [h]⟩
      rw [update_of_ne h]
      exact hs j (by simp [h,hj])
    simpa using sample_unique hu hv hd (hx i)

theorem JointBranch.unique {G H : (ι → ℂ) → ℂ} {C C' : ℝ} {d' : ℕ}
    (hg : JointBranch g G C d) (hh : JointBranch g H C' d') : EqOn G H (times ι) := by
  intro z hz
  apply free_complex hg.holomorphic hh.holomorphic _ univ z hz
  · exact fun i hi => (hi (mem_univ i)).elim
  intro j
  have hp : positive (sample ∘ j) := fun i => sample_pos _
  rw [hg.trace _ hp,hh.trace _ hp]

end Newton

end TensorOS
