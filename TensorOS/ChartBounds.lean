module

public import TensorOS.ChartDensities
public import TensorOS.RotationCost
public import TensorWightman.ForwardGrowth

@[expose] public section

/-!
# Polynomial growth of the Euclidean density away from coincidences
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
open MeasureTheory
namespace Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F : AnalyticData.Family r}
variable {B : ComponentData.Kernels r} {x : Events n}
open Wightman.Multiplet (multiplier)

lemma multiplier_norm (k : Fin 4) : ‖multiplier k‖ = 1 := by
  by_cases h : k = 0 <;> simp [multiplier,h]

lemma factors_norm (i : Fin n → Index r) : ‖factors i‖ = 1 := by
  simp [factors,Wightman.Multiplet.phase,norm_prod,multiplier_norm]

lemma wick_bound (x : Events n) : ‖wick x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  rw [wick,norm_mul,multiplier_norm,one_mul,Complex.norm_real]
  exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)

lemma family (hr : AnalyticData.Represents F B) (i : Fin n → Index r) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ (b : Indices i) (σ : Equiv.Perm (Fin n)),
      Forward.Estimate (afterFirst n) (B (reindex i b ∘ σ)) C N := by
  let A := fun p : Indices i × Equiv.Perm (Fin n) => B (reindex i p.1 ∘ p.2)
  have hs : ∀ p, Forward.Supported (afterFirst n) (A p) :=
    fun p => (hr (reindex i p.1 ∘ p.2)).supported
  have hb : ∀ f, Schwartz.BoundedAt A f := by
    intro f
    obtain ⟨C,hC⟩ := (finite_range fun p => ‖A p f‖).bddAbove
    exact ⟨C,fun p => hC (mem_range_self p)⟩
  obtain ⟨C,N,hC,he⟩ := Forward.family_growth hs hb
  exact ⟨C,N,hC,fun b σ => he (b,σ)⟩

lemma chart_bound (hr : AnalyticData.Represents F B) {C d : ℝ} {N : ℕ}
    (hd : 0 < d) (hd' : d ≤ 1) (hC : 0 < C) (p : Chart n)
    (hy : Chart.ordered d (p.place x)) (i : Fin n → Index r)
    (h : Forward.Estimate (afterFirst n) (B i) C N) :
    ‖euclideanTrace F i (p.place x)‖ ≤ C * (1 + 4*‖x‖ + d⁻¹)^N := by
  rw [euclideanTrace,norm_mul,factors_norm,one_mul]
  exact (congrArg norm ((hr i).agrees (wick_mem.mpr (hy.strict hd)))).le.trans (by
    apply (h d hd hd' _ hy.margin).trans
    gcongr
    exact (wick_bound _).trans (p.bound _))

lemma balance_chart {c δ t : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (hd : 0 < δ) (hv : δ ≤ 1) (ht : 0 ≤ t) :
    1 + 4 * t + (c*δ)⁻¹ ≤ 6 / c * ((1 + t) / δ) := by
  have hw : c*δ ≤ 1 := (mul_le_of_le_one_left hd.le hu).trans hv
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hw ht]

theorem moderate_of_estimate {A : Schwinger r} {C : ℝ} {N : ℕ} (i : Fin n → Index r)
    {a : Events n → ℂ} (hc : ContinuousOn a (clear n))
    (ha : ∀ p : Chart n, EqOn a (p.value A i) p.patch)
    (hC : 0 < C)
    (he : ∀ (x : Events n) (d : ℝ), 0 < d → d ≤ 1 → ∀ p : Chart n,
      Chart.ordered d (p.place x) → ∀ b : Indices i,
        ‖A (reindex i b ∘ p.perm) (p.place x)‖ ≤ C * (1 + 4*‖x‖ + d⁻¹)^N) :
    Moderate a := by
  refine ⟨hc,?_⟩
  obtain ⟨c,hc,hu,hp⟩ := Chart.uniform_order n
  refine ⟨Fintype.card (Indices i) * (C * (6/c)^N),N,by positivity,?_⟩
  intro x δ hx
  obtain ⟨p,hy⟩ := hp _ _ hx
  have hd := mul_pos hc hx.pos
  have hu' := (mul_le_of_le_one_left hx.pos.le hu).trans hx.le_one
  rw [ha p (hy.strict hd),Chart.value]
  calc
    _ ≤ ∑ _ : Indices i, C * (1 + 4*‖x‖ + (c*δ)⁻¹)^N := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun b _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (p.proper.tensor_cost i b)).trans
        (he _ _ hd hu' p hy b)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, mul_assoc, mul_assoc, ← mul_pow]
      have hδ := hx.pos
      gcongr
      exact balance_chart hc hu hx.pos hx.le_one (norm_nonneg _)

theorem moderate_of_charts (hr : AnalyticData.Represents F B) (i : Fin n → Index r)
    {a : Events n → ℂ} (hc : ContinuousOn a (clear n))
    (ha : ∀ p : Chart n, EqOn a (p.value (euclideanTrace F) i) p.patch) :
    Moderate a := by
  obtain ⟨C,N,hC,he⟩ := family hr i
  apply moderate_of_estimate i hc ha hC (N := N)
  intro x d hd hu p hy b
  exact chart_bound hr hd hu hC p hy _ (he _ _)

theorem gather_moderate (h : Matches S F) (hr : AnalyticData.Represents F B)
    (e : E1 S) (e₃ : E3 S) (i : Fin n → Index r) : Moderate (gather F i) :=
  have hf : Holomorphic F := fun _ => (hr _).extension.holomorphic
  moderate_of_charts hr i (gather_cont h hf e e₃ i)
    (fun p => gather_chart h hf e e₃ p i)

end Separated

end TensorOS
