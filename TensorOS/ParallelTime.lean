module

public import TensorOS.ClockBounds

@[expose] public section

/-!
# Complex time lines starting at weakly ordered heights

The continuity argument is adapted from TensorWightman v1.0.0,
InteriorPairing. It uses joint continuity and polynomial estimates.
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
open MeasureTheory JointVacuum Forward
open TimeSections (up up_mem)
namespace Chronos
open Complex (I)
variable {n : ℕ} {G : FunctionAt n} {a : Events n → ℂ} {u w : Fin n → ℝ}
  {v : Events n} {T : Functional n}
open Metric

lemma Continues.growth (h : Continues a G) (K : Set (RealPoints n)) (hk : IsCompact K)
    (he : K ⊆ Directions (afterFirst n)) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ x y : RealPoints n, y ∈ K →
      ‖wave G (point x y)‖ ≤ C * (1 + ‖x‖)^N := by
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨c,hc,hc',hm⟩ := compact_margin hk he
  obtain ⟨C,N,M,hC,hb⟩ := h.height |R| (abs_nonneg _)
  exact ⟨C/c^N,M,by positivity,fun x y hy =>
    hb () _ hc hc' _ _ ((hR _ hy).trans (le_abs_self _)) (hm y hy)⟩

theorem Continues.pairing_continuous (h : Continues a G) (f : Test n) (hy : y ∈ Directions (afterFirst n)) :
    ContinuousAt (pairing (wave G) f) y := by
  obtain ⟨R,hR,hk⟩ := nhds_basis_closedBall.mem_iff.mp ((directions_open (afterFirst n)).mem_nhds hy)
  obtain ⟨C,N,_,hb⟩ := h.growth _ (isCompact_closedBall y R) hk
  refine tendsto_integral_filter_of_dominated_convergence _
    ?_ ?_ ((Schwartz.weighted_integrable volume N f).const_mul C) ?_
  · filter_upwards [(directions_open (afterFirst n)).eventually_mem hy] with v hv
    exact ((slice_continuous h.wave_continuous hv).mul f.continuous).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds y hR] with v hv
    exact ae_of_all _ (Schwartz.weighted_majorant (g := fun x => wave G (point x v))
      (fun x => hb x v hv) f)
  filter_upwards with x
  have hp : Continuous (point x) :=
    (point_continuous n).comp (continuous_const.prodMk continuous_id)
  exact ((h.wave_continuous.continuousAt
    ((domain_open (afterFirst n)).mem_nhds (point_mem x hy))).comp hp.continuousAt).mul_const _

theorem Continues.interior_limit (h : Continues a G) (f : Test n) (y : RealPoints n)
    (hv : v ∈ Directions (afterFirst n)) :
    Tendsto (evaluate (liftHeight (wave G) v) y f) (𝓝[>] 0) (𝓝 (pairing (wave G) f v)) := by
  have ht : Tendsto (fun t : ℝ => t • y + v) (𝓝[>] 0) (𝓝 v) := by
    simpa [ContinuousWithinAt] using! ((continuous_id.smul (continuous_const (y := y))).add
      (continuous_const (y := v))).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  exact ((h.pairing_continuous f hv).tendsto.comp ht).congr'
    (Eventually.of_forall fun t => (evaluate_lift _ _ _ _ t).symm)

theorem Continues.parallel (h : Continues a G) (hu : StrictMono u)
    (hv : Forward.Margin (afterFirst n) 0 v) : OnRay (liftHeight (wave G) v) (up u) := by
  have hm (s : ℝ) (hs : 0 < s) := weak_add (directions_smul (up_mem hu) hs) hv
  refine ⟨fun {s} hs => ?_,h.lifted hu hv,fun t b ht _ => ?_⟩
  · simp only [liftHeight_apply]
    exact slice_continuous h.wave_continuous (hm s hs)
  have hc : Continuous (fun s : ℝ => s • up u + v) :=
    (continuous_id.smul continuous_const).add continuous_const
  obtain ⟨C,N,hC,hb⟩ := h.growth _ ((isCompact_Icc (a := t) (b := b)).image hc)
    (image_subset_iff.mpr fun s hs => hm s (ht.trans_le hs.1))
  refine ⟨C,N,hC,fun s hs x => ?_⟩
  rw [liftHeight_apply]
  exact hb x _ (mem_image_of_mem _ hs)

theorem Continues.ray (h : Continues a G) (hu : StrictMono u) :
    OnRay (wave G) (up u) := by
  have hm : Forward.Margin (afterFirst n) 0 0 := by
    intro i hi
    simp [Forward.margin,Forward.step,show i.val ≠ 0 from hi,Last.spatial]
  have he : liftHeight (wave G) 0 = wave G := by
    have hz : point (0 : Events n) 0 = 0 := by ext; simp [point]
    funext z; rw [liftHeight,hz,add_zero]
  simpa only [he] using! h.parallel hu hm

theorem Continues.boundary (h : Continues a G) (hu : StrictMono u) :
    ∃! T, FullTrace (wave G) (up u) T :=
  ParallelRays.tempered (HeightBounds.ray h.height (up_mem hu)) (fun _ => h.ray hu) ()

end Chronos

end TensorOS
