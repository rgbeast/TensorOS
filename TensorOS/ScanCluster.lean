module

public import TensorOS.MovingSpectrum

@[expose] public section

/-!
# Simple vacuum from shrinking probes at arbitrary long lags
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Scan

open TopologicalSpace Metric
open scoped InnerProductSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Tag : Type} {r : Tag → ℕ} {A : Schwinger r} {S : Distributions r}

variable {e : E2 S} {et : E1a S} {D : Readings r} {X : Centers}

/-- Each retained probe needs just one successful lag. No rate of convergence
as a function of that lag is imposed. -/
def Small (D : Readings r) :=
  ∀ n i, ∀ j m : ℕ, ∃ᶠ k : ℕ in atTop, direction k = j ∧
    ∃ q : ℕ, ((k:ℝ)^m)^2 * D n i k q ≤ 1 / ((k:ℝ)+1)

lemma Observes.small (h : Observes e et X D) (f : e.fixed et = e.vacuum) : Small D := by
  intro n i j m
  obtain ⟨a,_,_,he⟩ := h n i
  refine (returns j).mono fun k hk => ⟨hk,?_⟩
  let v := a (direction k) k
  have ht := (e.residual_limit et v).norm.pow 2
  rw [f,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  have hm := (ht.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul
      (((k:ℝ)^m)^2)
  rw [mul_zero] at hm
  obtain ⟨q,hq⟩ := (hm.eventually (ge_mem_nhds (show 0 < 1/((k:ℝ)+1) by positivity))).exists
  exact ⟨q,by rw [← he k _ (Nat.cast_nonneg _)]; exact hq⟩

lemma Observes.simple (h : Observes e et X D) (hd : OrderedDensity S A)
    (p : E1 S) (g : Small D) : e.fixed et = e.vacuum := by
  let L := e.fixed et - e.vacuum
  apply ContinuousLinearMap.ext_on (e.state_total hd)
  rintro _ ⟨w,rfl⟩
  obtain ⟨a,ha,_,he⟩ := h w.size w.labels
  have hz : Vanishes a L := by
    intro j m
    refine (g w.size w.labels j m).mono ?_
    rintro k ⟨hk,q,hq⟩
    rw [← he _ _ (Nat.cast_nonneg _),hk] at hq
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hq
    apply le_of_tendsto ((e.residual_limit et (a j k)).norm.pow 2)
    filter_upwards [eventually_ge_atTop ((q:ℝ)/2)] with t ht
    exact pow_le_pow_left₀ (norm_nonneg _) (e.residual_le et (by positivity) ht _) 2
  have hh := ha.annihilate (e.point_analytic hd p w.labels) hz _ w.positive
  rw [e.point_eq _ w.positive] at hh
  exact sub_eq_zero.mp hh

theorem Observes.cluster_iff (h : Observes e et X D) (hd : OrderedDensity S A)
    (u : Normalized S) (p : E1 S) (q : E3 S) : Small D ↔ E4 S :=
  (Iff.intro (h.simple hd p) h.small).trans (e.fixed_cluster et u p q)

end TensorOS.Scan
