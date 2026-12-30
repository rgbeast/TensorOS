module

public import TensorOS.TimeContinuity

@[expose] public section

/-!
# The strong limit at infinite time and the fixed subspace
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


namespace TensorOS.E2

open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ} (e : E2 S) (et : E1a S)

lemma heat_le (u : e.Space) (hs : 0 ≤ s) (ht : s ≤ t) :
    ‖e.heat et t u‖ ≤ ‖e.heat et s u‖ := by
  have h := e.heat_add et (sub_nonneg.mpr ht) hs u
  rw [sub_add_cancel] at h
  rw [h]
  exact e.heat_bound et _ _

theorem heat_limit (v : e.Space) :
    ∃ w, Tendsto (fun t => e.heat et t v) atTop (𝓝 w) := by
  let f (t : ℝ) := ‖e.heat et (max t 0 / 2) v‖^2
  have ha : Antitone f := by
    intro s t h
    exact pow_le_pow_left₀ (norm_nonneg _) (e.heat_le et _
      (div_nonneg (le_max_right ..) zero_le_two)
      (div_le_div_of_nonneg_right (max_le_max h le_rfl) zero_le_two)) _
  have hb : BddBelow (range f) := ⟨0,forall_mem_range.mpr fun _ => sq_nonneg _⟩
  let b := ⨅ t, f t
  have hs : Tendsto (fun p : ℝ × ℝ => p.1+p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    apply tendsto_atTop_mono' _ _ tendsto_fst
    filter_upwards [tendsto_snd.eventually (eventually_ge_atTop 0)] with p hp
    exact le_add_of_nonneg_right hp
  have hc : Tendsto (fun p : ℝ × ℝ => (⟪e.heat et p.1 v,e.heat et p.2 v⟫_ℂ).re)
      atTop (𝓝 b) := by
    refine ((tendsto_atTop_ciInf ha hb).comp hs).congr' ?_
    filter_upwards [eventually_ge_atTop ((0:ℝ),(0:ℝ))] with p hp
    have hu : 0 ≤ p.1 := hp.1
    have hv : 0 ≤ p.2 := hp.2
    rw [e.heat_symmetric et hu,← e.heat_add et hu hv,← e.heat_square et (add_nonneg hu hv)]
    simp only [Function.comp_apply,f,max_eq_left (add_nonneg hu hv)]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hd : Tendsto (fun t => ‖e.heat et t v‖^2) atTop (𝓝 b) :=
    (hc.comp tendsto_atTop_diagonal).congr fun _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← prod_atTop_atTop_eq] at hc
  have h₁ := hd.comp (tendsto_fst (g := atTop (α := ℝ)))
  have h₂ := hd.comp (tendsto_snd (f := atTop (α := ℝ)))
  have hh := ((h₁.sub (hc.const_mul 2)).add h₂).sqrt
  rw [show b - 2*b + b = 0 by ring,Real.sqrt_zero] at hh
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  rw [← prod_atTop_atTop_eq]
  apply hh.congr
  intro p
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),norm_sub_sq (𝕜 := ℂ)]
  rfl

/-- The orthogonal projection onto the zero energy space, defined
without a spectral measure or any OS II bound. -/
def fixed : e.Space →L[ℂ] e.Space :=
  let P := fun v => (e.heat_limit et v).choose
  let ht (v : e.Space) : Tendsto (fun t => e.heat et t v) atTop (𝓝 (P v)) :=
    (e.heat_limit et v).choose_spec
  let L : e.Space →ₗ[ℂ] e.Space := {
    toFun := P
    map_add' := fun x y => tendsto_nhds_unique (ht _) (((ht x).add (ht y)).congr fun _ =>
      (map_add _ x y).symm)
    map_smul' := fun c x => tendsto_nhds_unique (ht _) ((tendsto_const_nhds.smul (ht x)).congr fun _ =>
      (map_smul _ c x).symm) }
  L.mkContinuous 1 fun v => by
    rw [one_mul]
    exact le_of_tendsto (ht v).norm (Eventually.of_forall fun _ => e.heat_bound et _ _)

theorem tends_fixed (v : e.Space) :
    Tendsto (fun t => e.heat et t v) atTop (𝓝 (e.fixed et v)) := (e.heat_limit et v).choose_spec

theorem heat_fixed (v : e.Space) (hs : 0 ≤ s) :
    e.heat et s (e.fixed et v) = e.fixed et v := by
  refine tendsto_nhds_unique (((e.heat et s).continuous.tendsto _).comp (e.tends_fixed et v))
    (((e.tends_fixed et v).comp (tendsto_atTop_add_const_left _ s tendsto_id)).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact e.heat_add et hs ht v

theorem fixed_iff (v : e.Space) (hs : 0 < s) :
    e.fixed et v = v ↔ e.heat et s v = v := by
  refine ⟨fun h => by simpa only [h] using e.heat_fixed et v hs.le,fun h => ?_⟩
  have hk (k : ℕ) : e.heat et (k*s) v = v := by
    induction k with
    | zero => rw [Nat.cast_zero,zero_mul,e.heat_zero]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,e.heat_add et (by positivity) hs.le,h,ih]
  exact tendsto_nhds_unique ((e.tends_fixed et v).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs))
    (tendsto_const_nhds.congr fun k => (hk k).symm)

theorem fixed_idempotent (v : e.Space) : e.fixed et (e.fixed et v) = e.fixed et v :=
  (e.fixed_iff et _ one_pos).mpr (e.heat_fixed et v zero_le_one)

theorem fixed_symmetric (u v : e.Space) :
    ⟪e.fixed et u,v⟫_ℂ = ⟪u,e.fixed et v⟫_ℂ := by
  refine tendsto_nhds_unique ((e.tends_fixed et u).inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner (e.tends_fixed et v)).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact (e.heat_symmetric et hs _ _).symm

end TensorOS.E2
