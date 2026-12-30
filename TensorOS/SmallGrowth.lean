module

public import TensorOS.FiniteReflection
public import TensorOS.JointTimes

@[expose] public section

/-!
# Joint holomorphy and local bounds with no common growth rate in the arity
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset Real
variable {I ι : Type} {K : PairKernel I} {E : Ensemble} {n k M : ℕ} {ε A : ℝ}
open Metric
variable [Fintype ι] {ρ : ι → ℝ} {f : (ι → ℕ) → ℂ} {w z : ι → ℂ} {C : ℝ}

lemma SmallGrowth.estimate (h : SmallGrowth f C ε) (ht : ∀ i, ρ i < 1)
    (hw : w ∈ patch ρ) (m : ι → ℕ) :
    ‖term f m w‖ ≤ majorant C 0 (fun i => exp ε * ρ i) m := by
  rw [term,norm_mul,mul_comm,majorant,multBasis,norm_prod]
  apply (mul_le_mul_of_nonneg_right (h.2 m) (by positivity)).trans
  rw [mul_assoc,mul_comm ε,exp_nat_mul,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ h.1
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  rw [mass,pow_zero,mul_one,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (upper (ht i) (hw i).le _) (by positivity)

lemma margin (hz : z ∈ times ι) :
    ∃ (ρ : ι → ℝ) (ε : ℝ), coord ∘ z ∈ patch ρ ∧ 0 < ε ∧
      (∀ i, 0 ≤ ρ i) ∧ (∀ i, ρ i < 1) ∧ ∀ i, exp ε * ρ i < 1 := by
  let ρ (i : ι) := decay (decay ‖coord (z i)‖)
  have h (i) := mem_ball_zero_iff.mp (coord_mem (hz i))
  have ht (i) : ρ i < 1 := by unfold ρ decay; linarith [h i]
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, exp ε * ρ i < 1 := by
    apply eventually_all.mpr
    intro i
    have he : ContinuousWithinAt (fun x => exp x * ρ i) (Ioi 0) 0 :=
      (Real.continuous_exp.mul continuous_const).continuousWithinAt
    exact he.eventually (gt_mem_nhds (by simpa using ht i))
  obtain ⟨ε,hε,hu⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hh).exists
  exact ⟨ρ,ε,(fun i => by simp only [Function.comp_apply,ρ,decay]; linarith [h i]),
    hε,(fun _ => by unfold ρ decay; positivity),ht,hu⟩

theorem ClosedUnderCuts.holomorphic (hs : ClosedUnderCuts K E) (h : ReflectionKernel K)
    (hb : BoundedArity E) (he : E ι n f) : DifferentiableOn ℂ (extend f) (times ι) := by
  intro z hz
  obtain ⟨ρ,ε,hm,hε,hp,ht,hu⟩ := margin hz
  obtain ⟨C,hC,hc⟩ := hs.subexponential (ι := ι) h hb n hε
  have hd := series_diffAt hm ht
    (majorant_summable hC (fun i => mul_nonneg (exp_pos _).le (hp i)) hu 0)
    (f := f) (fun m u h' => (hc f he).estimate ht h' m)
  have hc' : DifferentiableOn ℂ (fun u : ι → ℂ => coord ∘ u) (times ι) :=
    differentiableOn_pi.mpr fun i =>
      coord_diff.comp (differentiable_apply i).differentiableOn fun _ hu => hu i
  exact hd.comp_differentiableWithinAt z (hc' z hz)

theorem ClosedUnderCuts.locally_bounded (hs : ClosedUnderCuts K E) (h : ReflectionKernel K)
    (hb : BoundedArity E) (n : ℕ) (hz : z ∈ times ι) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ times ι ∧
      ∃ B : ℝ, ∀ f, E ι n f → ∀ u ∈ closedBall z r, ‖extend f u‖ ≤ B := by
  obtain ⟨ρ,ε,hm,hε,hp,ht,hu⟩ := margin hz
  obtain ⟨C,hC,hc⟩ := hs.subexponential (ι := ι) h hb n hε
  have hd : ContinuousAt (fun u : ι → ℂ => coord ∘ u) z := continuousAt_pi.mpr fun i =>
    ((coord_diff.continuousOn _ (hz i)).continuousAt (right_open.mem_nhds (hz i))).comp (f := fun u : ι → ℂ => u i)
      (continuous_apply i).continuousAt
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((times_open _).mem_nhds hz) (hd.eventually ((patch_open _).mem_nhds hm)))
  let M := majorant C 0 (fun i => exp ε * ρ i)
  have hi : Summable M :=
    majorant_summable hC (fun i => mul_nonneg (exp_pos _).le (hp i)) hu 0
  refine ⟨r,hr,fun u hv => (hr' hv).1,∑' m, M m,fun f hf u hv => ?_⟩
  have hh := (hc f hf).estimate ht (hr' hv).2
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hi
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hh hi)

end Newton

end TensorOS
