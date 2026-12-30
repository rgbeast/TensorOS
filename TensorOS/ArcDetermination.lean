module

public import TensorOS.ShrinkingArcs

@[expose] public section

/-!
# From infinitely many readings on each ray to the whole chamber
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

variable {x : Pos n} {v : Events n → H} {a : ℕ → ℕ → H}
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]

lemma propagate (hv : AnalyticOnNhd ℝ v (positiveTimes n)) (L : H →L[ℂ] G)
    (h : ∀ j, ∀ᶠ t in 𝓝 (0:ℝ), L (v (line x j t)) = 0) :
    ∀ y ∈ positiveTimes n, L (v y) = 0 := by
  have he : (positiveTimes n).domRestrict (L ∘ v) = fun _ => 0 := by
    apply (dense x).equalizer
      (continuousOn_iff_continuous_domRestrict.mp (L.continuous.comp_continuousOn hv.continuousOn))
      continuous_const
    funext j
    let B := L.restrictScalars ℝ
    have hl : AnalyticOnNhd ℝ (B ∘ (v ∘ line x j)) (Icc (0:ℝ) 1) := by
      intro t ht
      exact (B.analyticAt _).comp (on_lines hv x j t ht)
    have h₁ := hl.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
      analyticOnNhd_const isPreconnected_Icc (left_mem_Icc.mpr zero_le_one)
      (h j) (right_mem_Icc.mpr zero_le_one)
    change B (v (destination x j).val) = 0
    simpa only [Function.comp_apply,line,one_smul,add_sub_cancel] using h₁
  exact fun y hy => congrFun he ⟨y,hy⟩

omit [NormedSpace ℂ G] in
lemma limit_zero {z : G} {u : ℕ → G} (ht : Tendsto u atTop (𝓝 z))
    (h : ∃ᶠ k : ℕ in atTop, ‖u k‖^2 ≤ 1 / ((k:ℝ)+1)) : z = 0 := by
  by_contra hn
  have he := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt (ht.norm.pow 2)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  obtain ⟨k,hk,he⟩ := (h.and_eventually he).exists
  exact hk.not_gt he

def Vanishes (a : ℕ → ℕ → H) (L : H →L[ℂ] G) :=
  ∀ j m : ℕ, ∃ᶠ k : ℕ in atTop, ‖(k:ℝ)^m • L (a j k)‖^2 ≤ 1/((k:ℝ)+1)

theorem Tracks.annihilate (ha : Tracks x v a) (hv : AnalyticOnNhd ℝ v (positiveTimes n))
    {L : H →L[ℂ] G} (h : Vanishes a L) :
    ∀ y ∈ positiveTimes n, L (v y) = 0 :=
  propagate (x := x) hv L (fun j => (ha j).detect (length_pos x j)
    (on_lines hv x j _ (left_mem_Icc.mpr zero_le_one)) L
    (fun m _ ht => limit_zero ht (h j m)))

theorem Tracks.zero (ha : Tracks x v a) (hv : AnalyticOnNhd ℝ v (positiveTimes n))
    {L : H →L[ℂ] G} (h : ∀ j, ∃ᶠ k in atTop, L (a j k) = 0) :
    ∀ y ∈ positiveTimes n, L (v y) = 0 := by
  refine ha.annihilate hv (fun j m => (h j).mono ?_)
  intro k hk
  rw [hk,smul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

variable [CompleteSpace H] {R : ℕ → H →L[ℂ] H} {d : ℝ}

theorem Tracks.steps (ha : Tracks x v a) (hv : AnalyticOnNhd ℝ v (positiveTimes n))
    (L : Decay.Laws R) (hd : 0 < d) (hr : ∀ j, Decay.Rate R d (a j)) :
    ∀ y ∈ positiveTimes n, Decay.Steps R d (v y) := by
  let W := Decay.space L hd
  let Q := ContinuousLinearMap.id ℂ H - W.starProjection
  have hm (u : H) : Q u = 0 ↔ Decay.Steps R d u := by
    change u - W.starProjection u = 0 ↔ u ∈ W
    rw [sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]
  have hh (j : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), Q (v (line x j t)) = 0 :=
    (L.detect hd (ha j) (length_pos x j) (on_lines hv x j _ (left_mem_Icc.mpr zero_le_one))
      (hr j)).mono fun _ ht => (hm _).mpr ht
  exact fun y hy => (hm _).mp (propagate hv Q hh y hy)

end TensorOS.Scan
