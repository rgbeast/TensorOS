module

public import TensorWightman.NormalFamily
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# A norm-convergent Vitali theorem for Banach-valued functions

Test differences of approximants against every dual vector of norm at
most one. The auxiliary filter is unrestricted in the dual variable.
Scalar Vitali convergence then controls the norm uniformly in that
variable, without compactness of balls in the target Banach space.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace VectorVitali
open NormalFamily Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℕ → ℂ → E} {V S : Set ℂ}

def LocalBounds (F : ℕ → ℂ → E) (V : Set ℂ) : Prop :=
  ∀ z ∈ V, ∃ R > 0, closedBall z R ⊆ V ∧
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ w ∈ closedBall z R, ‖F n w‖ ≤ C

omit [NormedSpace ℂ E] in
lemma bounded {C : ℝ} (ho : IsOpen V) (h : ∀ n w, w ∈ V → ‖F n w‖ ≤ C) : LocalBounds F V := by
  intro z hz
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  exact ⟨R,hR,hs,C,Eventually.of_forall fun n w hw => h n w (hs hw)⟩

abbrev BallDual (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  {l : StrongDual ℂ E // ‖l‖ ≤ 1}

lemma eval_bound (l : BallDual E) (x : E) : ‖l.val x‖ ≤ ‖x‖ :=
  (l.val.le_opNorm x).trans ((mul_le_mul_of_nonneg_right l.property (norm_nonneg x)).trans_eq
    (one_mul _))

abbrev indices (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := (ℕ × ℕ) × BallDual E

def test (F : ℕ → ℂ → E) (k : indices E) (z : ℂ) : ℂ :=
  k.2.val (F k.1.1 z - F k.1.2 z)

lemma scalar (ho : IsOpen V) (hd : ∀ n, DifferentiableOn ℂ (F n) V)
    (hb : LocalBounds F V) (hs : Determines V S)
    (hc : ∀ z ∈ S, CauchySeq (fun n => F n z)) :
    TendstoLocallyUniformlyOn (test F) (fun _ => 0) (atTop ×ˢ ⊤) V := by
  have : Nonempty (BallDual E) := ⟨⟨0, by simp⟩⟩
  have hk : Bounds (test F) (atTop ×ˢ ⊤) V := by
    intro z hz
    obtain ⟨R,hR,hu,C,ht⟩ := hb z hz
    obtain ⟨N,hN⟩ := eventually_atTop.1 ht
    refine ⟨R,hR,hu,C+C,?_⟩
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (N,N))] with k h w hw
    exact (eval_bound _ _).trans ((norm_sub_le _ _).trans
      (add_le_add (hN _ h.1 w hw) (hN _ h.2 w hw)))
  refine hk.vitali ho (fun k => k.2.val.differentiable.comp_differentiableOn
    ((hd _).sub (hd _))) hs (differentiableOn_const _) ?_
  intro z hz
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc z hz) ε hε
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (N,N))] with k h
  rw [dist_zero_right]
  exact (eval_bound _ _).trans_lt (by simpa only [dist_eq_norm] using! hN _ h.1 _ h.2)

lemma uniform_cauchy (h : TendstoLocallyUniformlyOn (test F) (fun _ => 0) (atTop ×ˢ ⊤) V)
    {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ V) :
    ∃ U ∈ 𝓝[V] z, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ w ∈ U, dist (F m w) (F n w) < ε := by
  obtain ⟨U,hU,he⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h ε hε z hz
  obtain ⟨p,hp,q,hq,H⟩ := eventually_prod_iff.mp he
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self.mp hp
  refine ⟨U,hU,N,fun m hm n hn w hw => ?_⟩
  obtain ⟨l,hl,heq⟩ := exists_dual_vector'' ℂ (F m w - F n w)
  have h' := H (hN m n hm hn) (eventually_top.mp hq ⟨l,hl⟩) w hw
  change dist 0 (l (F m w - F n w)) < ε at h'
  rw [dist_zero_left, heq, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at h'
  rwa [dist_eq_norm]

theorem limit [CompleteSpace E] (ho : IsOpen V) (hd : ∀ n, DifferentiableOn ℂ (F n) V)
    (hb : LocalBounds F V) (hs : Determines V S) (hc : ∀ z ∈ S, CauchySeq (fun n => F n z)) :
    ∃ G, DifferentiableOn ℂ G V ∧ TendstoLocallyUniformlyOn F G atTop V := by
  have h := scalar ho hd hb hs hc
  let G := fun z => limUnder atTop (fun n => F n z)
  have ht (z : ℂ) (hz : z ∈ V) : Tendsto (fun n => F n z) atTop (𝓝 (G z)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨U,hU,N,hN⟩ := uniform_cauchy h hε hz
    exact ⟨N,fun m hm n hn => hN m hm n hn z (mem_of_mem_nhdsWithin hz hU)⟩
  have hu : TendstoLocallyUniformlyOn F G atTop V := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε z hz => ?_
    obtain ⟨U,hU,N,hN⟩ := uniform_cauchy h (half_pos hε) hz
    refine ⟨U ∩ V,inter_mem hU self_mem_nhdsWithin,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn w hw
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    apply le_of_tendsto ((ht w hw.2).dist (tendsto_const_nhds (x := F n w)))
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN m hm n hn w hw.1).le
  exact ⟨G,hu.differentiableOn (Eventually.of_forall hd) ho,hu⟩

end VectorVitali

end TensorOS
