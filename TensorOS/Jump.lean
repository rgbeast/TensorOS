module

public import TensorOS.Heights

@[expose] public section

/-!
# A jump estimate on the face with a tied adjacent pair

At each real point in the spacelike region the same holomorphic chart
works for both orders and for nearby real configurations. Compactness
turns the neighborhood estimate into a uniform estimate on a test support.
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
open Forward (point Directions)
open JointVacuum (adjacent)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F : AnalyticData.Family r}

def jump (F : AnalyticData.Family r) (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r)
    (y x : Events n) : ℂ :=
  F i (point x y) - F (i ∘ σ) (point (rearrange σ x) y)

lemma CommonExtension.small {σ : Equiv.Perm (Fin n)} {i : Fin n → Index r} {x y : Events n}
    (h : CommonExtension F σ i (point x y)) (he : rearrange σ y = y)
    {r₀ : ℝ} (hr : 0 < r₀) :
    ∀ᶠ p : Events n × Events n in 𝓝 (x,y),
      p.2 ∈ Directions (afterFirst n) → ‖jump F σ i p.2 p.1‖ < r₀ := by
  obtain ⟨V,G,ho,hm,hg,h₁,h₂⟩ := h
  let f (p : Events n × Events n) := point p.1 p.2
  let g (p : Events n × Events n) := point p.1 ((rearrange σ).symm p.2)
  have hf : Continuous f := Forward.point_continuous _
  have hk : Continuous g := (Forward.point_continuous _).comp
    (continuous_fst.prodMk ((rearrange σ).symm.continuous.comp continuous_snd))
  have he' : g (x,y) = point x y :=
    congrArg (point x) ((rearrange σ).symm_apply_eq.mpr he.symm)
  have tf : Tendsto f (𝓝 (x,y)) (𝓝 (point x y)) := hf.tendsto _
  have tg : Tendsto g (𝓝 (x,y)) (𝓝 (point x y)) := he' ▸ hk.tendsto _
  have hc := (hg.continuousOn.continuousAt (ho.mem_nhds hm)).tendsto
  have hl := ((hc.comp tf).sub (hc.comp tg)).norm
  rw [sub_self,norm_zero] at hl
  filter_upwards [tf.eventually (ho.eventually_mem hm), tg.eventually (ho.eventually_mem hm),
    hl.eventually (gt_mem_nhds hr)] with p ha hb hd hy
  have heq : rearrangeC σ (g p) = point (rearrange σ p.1) p.2 := by
    change point (rearrange σ p.1) (rearrange σ ((rearrange σ).symm p.2)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hz : rearrangeC σ (g p) ∈ tube n := heq.symm ▸ Forward.point_mem _ hy
  change ‖G (f p) - G (g p)‖ < r₀ at hd
  rw [h₁ (show f p ∈ _ from ⟨ha,Forward.point_mem _ hy⟩),
      h₂ (show g p ∈ _ from ⟨hb,hz⟩),Function.comp_apply,heq] at hd
  exact hd

theorem jump_small (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin (n+2) → Index r) (k : Fin (n+1)) {δ : ℝ} (hd : 0 < δ)
    {K : Set (Events (n+2))} (hc : IsCompact K) (hs : K ⊆ Apart k) {r₀ : ℝ} (hr : 0 < r₀) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ‖jump F (adjacent k) i (heights k δ ε) x‖ < r₀ := by
  have hu : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ K, 0 < ε →
      ‖jump F (adjacent k) i (heights k δ ε) x‖ < r₀ := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    have ht := heights_tied k hd
    have he := common_extension h hf e e₃ (adjacent k) i (tied_rotatable ht (hs hx))
    have hp : Continuous (fun p : ℝ × Events (n+2) => (p.2,heights k δ p.1)) :=
      continuous_snd.prodMk ((heights_continuous k).comp
        (continuous_const.prodMk continuous_fst))
    exact ((hp.tendsto (0,x)).eventually (he.small ht.fixed hr)).mono
      (fun _ hh hε => hh (heights_inside k hd hε))
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε hε he
  exact fun x hx => hε x hx he

end TensorOS
