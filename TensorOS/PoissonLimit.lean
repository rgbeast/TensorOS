module

public import TensorOS.Poisson

@[expose] public section

/-!
# Convergence on the nonnegative real axis

At mesh 1/N the variance is t/N. A quadratic majorant for the norm of
the error suffices, so continuity and a uniform bound replace any prior
smoothness or analyticity assumption.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Poisson

lemma mass_succ (x : ℝ) (k : ℕ) :
    mass x (k+1) * ((k+1 : ℕ) : ℝ) = x * mass x k := by
  simp only [mass, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp [Nat.factorial_ne_zero]

lemma mass_first (x : ℝ) : HasSum (fun k : ℕ => mass x k * k) x := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  simpa only [mass_succ, mul_one] using (mass_total x).mul_left x

lemma mass_second (x : ℝ) : HasSum (fun k : ℕ => mass x k * k^2) (x * (x+1)) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero]
  refine (((mass_first x).add (mass_total x)).mul_left x).congr_fun fun k => ?_
  rw [sq, ← mul_assoc, mass_succ, Nat.cast_add, Nat.cast_one]
  ring

lemma mass_variance {N : ℝ} (hN : 0 < N) (t : ℝ) :
    HasSum (fun k : ℕ => mass (N*t) k * ((k:ℝ) / N - t)^2) (t/N) := by
  have h := (((mass_second (N*t)).mul_right (N^2)⁻¹).sub
    ((mass_first (N*t)).mul_right (2*t/N))).add ((mass_total (N*t)).mul_right (t^2))
  convert h using 1
  · funext k
    field_simp
    ring
  · field_simp
    ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {v : ℝ → E} {C : ℝ} {t : ℝ}

def mesh (v : ℝ → E) (N k : ℕ) := v (k/N : ℝ)

def approx (v : ℝ → E) (N : ℕ) (z : ℂ) := avg (mesh v N) (N*z)

omit [NormedSpace ℂ E] [CompleteSpace E] in
lemma mesh_bound (hv : ∀ s, 0 ≤ s → ‖v s‖ ≤ C) (N k : ℕ) : ‖mesh v N k‖ ≤ C :=
  hv _ (by positivity)

lemma approx_diff (hv : ∀ s, 0 ≤ s → ‖v s‖ ≤ C) (N : ℕ) :
    Differentiable ℂ (approx v N) :=
  (differentiable (mesh_bound hv N)).comp ((differentiable_const (N : ℂ)).mul differentiable_id)

omit [NormedSpace ℂ E] [CompleteSpace E] in
lemma error_majorant (hv : ∀ s, 0 ≤ s → ‖v s‖ ≤ C)
    (ht : 0 ≤ t) (hc : ContinuousWithinAt v (Ici 0) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ s, 0 ≤ s → ‖v s - v t‖ ≤ ε + B * (s-t)^2 := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp hc ε hε
  have hC := (norm_nonneg _).trans (hv t ht)
  refine ⟨2*C/δ^2, fun s hs => ?_⟩
  by_cases hlt : dist s t < δ
  · exact (dist_eq_norm (v s) (v t) ▸ h (mem_Ici.mpr hs) hlt).le.trans
      (le_add_of_nonneg_right (by positivity))
  · have hk := le_of_not_gt hlt
    rw [Real.dist_eq] at hk
    have hm : δ^2 ≤ (s-t)^2 := by simpa using pow_le_pow_left₀ hδ.le hk 2
    calc
      _ ≤ C + C := (norm_sub_le _ _).trans (add_le_add (hv s hs) (hv t ht))
      _ = 2*C/δ^2 * δ^2 := by field_simp; ring
      _ ≤ 2*C/δ^2 * (s-t)^2 := by gcongr
      _ ≤ _ := le_add_of_nonneg_left hε.le

lemma approx_real (hv : ∀ s, 0 ≤ s → ‖v s‖ ≤ C) (ht : 0 ≤ t)
    (hc : ContinuousWithinAt v (Ici 0) t) :
    Tendsto (fun N : ℕ => approx v N t) atTop (𝓝 (v t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B,hB⟩ := error_majorant hv ht hc (half_pos hε)
  have htend : Tendsto (fun N : ℕ => ε/2 + B*(t/N)) atTop (𝓝 (ε/2)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := ε/2)).add
        ((tendsto_const_nhds (x := t)).div_atTop tendsto_natCast_atTop_atTop |>.const_mul B)
  filter_upwards [htend.eventually (gt_mem_nhds (half_lt_self hε)), eventually_gt_atTop 0]
    with N hN hpos
  have hn : 0 < (N:ℝ) := by exact_mod_cast hpos
  have hsum := ((mass_total (N*t)).mul_left (ε/2)).add ((mass_variance hn t).mul_left B)
  rw [mul_one] at hsum
  have hmass : HasSum (weight ((N*t : ℝ) : ℂ)) 1 := by
    simp_rw [show weight ((N*t : ℝ) : ℂ) = fun k => (mass (N*t) k : ℂ) from
      funext (weight_real _)]
    simpa using! (mass_total (N*t)).map Complex.ofRealCLM Complex.continuous_ofReal
  have he := (summable (mesh_bound hv N) ((N*t : ℝ) : ℂ)).hasSum.sub
    (hmass.smul_const (v t))
  rw [one_smul] at he
  rw [dist_eq_norm, approx, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, avg, ← he.tsum_eq]
  suffices ∀ k : ℕ, ‖weight ((N*t : ℝ) : ℂ) k • mesh v N k -
          weight ((N*t : ℝ) : ℂ) k • v t‖ ≤
        ε/2 * mass (N*t) k + B * (mass (N*t) k * ((k:ℝ) / N - t)^2) by
    have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) this hsum.summable
    exact (norm_tsum_le_tsum_norm hnorm).trans_lt
      ((hnorm.tsum_le_tsum this hsum.summable).trans_lt (hsum.tsum_eq.trans_lt hN))
  intro k
  have hp := mass_nonneg (mul_nonneg hn.le ht) k
  rw [← smul_sub, norm_smul, weight_real, Complex.norm_real, Real.norm_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (hB (k/N) (by positivity)) hp).trans_eq (by ring)

end Poisson

end TensorOS
