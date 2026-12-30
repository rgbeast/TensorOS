module

public import TensorOS.TimeLimits
public import TensorOS.GappedReconstruction

@[expose] public section

/-!
# Recognizing a simple vacuum on any total family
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

def vacuum : e.Space →L[ℂ] e.Space := (innerSL ℂ e.omega).smulRight e.omega

def residual (t : ℝ) : e.Space →L[ℂ] e.Space := e.heat et t - e.vacuum

lemma vacuum_apply (v : e.Space) : e.vacuum v = ⟪e.omega,v⟫_ℂ • e.omega := rfl

lemma residual_apply (t : ℝ) (v : e.Space) :
    e.residual et t v = e.heat et t v - ⟪e.omega,v⟫_ℂ • e.omega := rfl

lemma heat_residual (hs : 0 ≤ s) (ht : 0 ≤ t) (v : e.Space) :
    e.heat et s (e.residual et t v) = e.residual et (s+t) v := by
  rw [residual_apply,residual_apply,map_sub,map_smul,e.heat_omega et hs,e.heat_add et hs ht]

lemma residual_heat (hs : 0 ≤ s) (ht : 0 ≤ t) (v : e.Space) :
    e.residual et s (e.heat et t v) = e.residual et (s+t) v := by
  rw [residual_apply,residual_apply,← e.heat_symmetric et ht,e.heat_omega et ht,
    e.heat_add et hs ht]

lemma residual_le (hs : 0 ≤ s) (ht : s ≤ t) (v : e.Space) :
    ‖e.residual et t v‖ ≤ ‖e.residual et s v‖ := by
  have h := e.heat_residual et (sub_nonneg.mpr ht) hs v
  rw [sub_add_cancel] at h
  rw [← h]
  exact e.heat_bound et _ _

lemma residual_packet (u : Normalized S) (a : Packet r) (hs : 0 ≤ s) :
    ‖e.residual et (s/2) (e.vector a)‖^2 = (connected S s a a).re := by
  have ht := div_nonneg hs zero_le_two
  have he : e.residual et (s/2) (e.vector a) = e.fluctuation (a.later _ ht) := by
    rw [residual_apply,e.packet_mean,e.heat_vector et _ ht,fluctuation,mean_later et]
  rw [he,e.fluctuation_later et u,add_halves]

lemma residual_limit (v : e.Space) :
    Tendsto (fun t => e.residual et t v) atTop (𝓝 (e.fixed et v - e.vacuum v)) :=
  (e.tends_fixed et v).sub_const (e.vacuum v)

/-- One time per vector per tolerance is enough. No rate is required. -/
theorem fixed_test (v : e.Space) (hs : 0 < s) :
    e.fixed et v = e.vacuum v ↔
    ∀ j : ℕ, ∃ k : ℕ, ‖e.residual et (k*s/2) v‖^2 < 1 / ((j:ℝ)+1) := by
  have ht := ((e.residual_limit et v).norm.pow 2)
  constructor
  · intro h j
    rw [h,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht
    have hl : Tendsto (fun k : ℕ => (k:ℝ)*s/2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hs).atTop_div_const (by norm_num)
    exact ((ht.comp hl).eventually (gt_mem_nhds (by positivity))).exists
  intro h
  by_contra he
  have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr he)
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hp
  obtain ⟨k,hk⟩ := h j
  apply (hk.trans hj).not_ge
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop ((k:ℝ)*s/2)] with t ht
  exact pow_le_pow_left₀ (norm_nonneg _) (e.residual_le et (by positivity) ht v) _

theorem total_fixed_iff {I : Type} {a : I → e.Space} (h : Last.Total a) (hs : 0 < s) :
    e.fixed et = e.vacuum ↔
    ∀ (i : I) (j : ℕ), ∃ k : ℕ, ‖e.residual et (k*s/2) (a i)‖^2 < 1 / ((j:ℝ)+1) := by
  simp only [← e.fixed_test et _ hs]
  refine ⟨fun he _ => by rw [he],fun he => ContinuousLinearMap.ext_on h ?_⟩
  rintro _ ⟨i,rfl⟩
  exact he i

theorem packet_fixed_iff (u : Normalized S) (hs : 0 < s) :
    e.fixed et = e.vacuum ↔ TimeSmall S s := by
  rw [e.total_fixed_iff et (PacketGrid.total e) hs]
  simp only [e.residual_packet et u _ (mul_nonneg (Nat.cast_nonneg _) hs.le)]
  exact ⟨fun h a ha => h ⟨a,ha⟩,fun h a => h a.val a.property⟩

theorem fixed_cluster (u : Normalized S) (v : E1 S) (p : E3 S) :
    e.fixed et = e.vacuum ↔ E4 S :=
  (e.packet_fixed_iff et u one_pos).trans (timeSmall_iff u v e p one_pos)

theorem one_time (hs : 0 < s) : e.fixed et = e.vacuum ↔
    ∀ v, e.heat et s v = v → v = ⟪e.omega,v⟫_ℂ • e.omega := by
  constructor
  · intro h v hv
    exact ((e.fixed_iff et v hs).mpr hv).symm.trans (DFunLike.congr_fun h v)
  intro h
  apply ContinuousLinearMap.ext
  intro v
  have ho : e.fixed et e.omega = e.omega :=
    (e.fixed_iff et _ hs).mpr (e.heat_omega et hs.le)
  rw [h _ (e.heat_fixed et v hs.le),← e.fixed_symmetric et,ho,e.vacuum_apply]

end TensorOS.E2
