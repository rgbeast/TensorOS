module

public import TensorOS.GramEstimate

@[expose] public section

/-!
# A local Hilbert norm majorant for a real analytic Gram kernel
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Real NNReal ENNReal InnerProductSpace

namespace TensorOS.Gram

variable {ι J : Type} [Fintype ι] {n : ℕ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : V ι → H} {d : ℝ} {R : ℝ≥0} {r : ℝ≥0∞}
  {p : FormalMultilinearSeries ℝ (V ι × V ι) ℝ}

def kernel {E : Type} (v : E → H) (z : E × E) := ⟪v z.1,v z.2⟫_ℝ

lemma blocks (h : HasFPowerSeriesOnBall (kernel v) p 0 r)
    {x : J → V ι} (hpair : ∀ j k, (d • x j,d • x k) ∈ eball (0 : V ι × V ι) r)
    (s : Finset J) (c : J → ℝ) :
    HasSum (fun n => block s c x (p n) d) (‖∑ j ∈ s, c j • v (d • x j)‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,← mul_assoc,block]
  refine hasSum_sum fun j _ => hasSum_sum fun k _ => ?_
  have hh := h.hasSum (hpair j k)
  rw [zero_add] at hh
  rw [real_inner_comm]
  exact hh.mul_left (c j * c k)

def neighborhood (ι : Type) [Fintype ι] := Region ι ∩ ball 0 1

lemma near_zero (ι : Type) [Fintype ι] : neighborhood ι ∈ 𝓝 (0 : V ι) :=
  inter_mem (eball_mem_nhds 0 (radius_pos ι)) (ball_mem_nhds _ one_pos)

lemma majorant (h : HasFPowerSeriesOnBall (kernel v) p 0 r)
    (hR : ↑R < r) (hd : 0 < d) (h₀ : d ≤ R) (hr : Fintype.card (Side ι) * d ≤ R)
    {x : J → V ι} (hx : ∀ j, x j ∈ neighborhood ι) (s : Finset J) (c : J → ℝ) :
    ‖∑ j ∈ s, c j • v (d • x j)‖ ≤
      Real.sqrt (∑' n, ‖p n‖ * (R:ℝ)^n) * ‖∑ j ∈ s, c j • feature (x j)‖ := by
  have hv (j : J) : ‖d • x j‖ < R := by
    have hz := mem_ball_zero_iff.mp (hx j).2
    rw [norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_lt_of_lt_one_right hd hz).trans_le h₀
  have hpair (j k : J) : (d • x j,d • x k) ∈ eball (0 : V ι × V ι) r := by
    apply eball_subset_eball hR.le
    rw [eball_coe,mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (hv j) (hv k)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (tsum_nonneg fun _ => by positivity)]
  exact hasSum_le (fun n => block_le s c (fun j => (hx j).1) (p n) hd.le hr)
    (blocks h hpair s c) ((p.summable_norm_mul_pow (hR.trans_le h.r_le)).hasSum.mul_right _)

lemma scale (h : AnalyticAt ℝ (kernel v) 0) :
    ∃ d C : ℝ, 0 < d ∧ ∀ (J : Type) (x : J → neighborhood ι) (s : Finset J) (c : J → ℝ),
      ‖∑ j ∈ s, c j • v (d • (x j).val)‖ ≤ C * ‖∑ j ∈ s, c j • feature (x j).val‖ := by
  obtain ⟨p,r,h⟩ := h
  obtain ⟨R,hR,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have hpos : 0 < (R:ℝ) := by exact_mod_cast ENNReal.coe_pos.mp hR
  let N : ℝ := Fintype.card (Side ι)
  have hN : 0 ≤ N := by unfold N; positivity
  let d := (R:ℝ) / (N+1)
  have hd : 0 < d := by unfold d; positivity
  have he : (N+1) * d = (R:ℝ) := mul_div_cancel₀ _ (by positivity)
  have h₀ : d ≤ (R:ℝ) := by nlinarith
  have hh : N * d ≤ (R:ℝ) := by nlinarith
  exact ⟨d,_,hd,fun _ x => majorant h hr hd h₀ hh (x := fun j => (x j).val)
    (fun j => (x j).property)⟩

end TensorOS.Gram
