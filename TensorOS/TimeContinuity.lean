module

public import TensorOS.TimeLaws
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# Strong continuity of time and space translations before reconstruction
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

lemma strong_of_packets {X : Type} [TopologicalSpace X] (T : X → e.Space →L[ℂ] e.Space)
    (hb : ∀ (x : X) v, ‖T x v‖ ≤ ‖v‖)
    (h : ∀ a : Packet r, Continuous (fun x : X × X => ⟪T x.1 (e.vector a),T x.2 (e.vector a)⟫_ℂ))
    (v : e.Space) : Continuous (fun t => T t v) := by
  have hc (w : e.Space) (hw : w ∈ Submodule.span ℂ (range e.vector)) :
      Continuous (fun t => T t w) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a,rfl⟩ := hw
      exact continuous_iff_continuousAt.mpr fun _ =>
        VectorLimits.gram_continuousAt (h a).continuousAt
    | zero => simp only [map_zero]; exact continuous_const
    | add a b _ _ ha hb => simp only [map_add]; exact ha.add hb
    | smul c a _ ha => simp only [map_smul]; exact (continuous_const (y := c)).smul ha
  apply continuous_of_uniform_approx_of_continuous
  intro U hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp (e.reflectionSpace.total v) ε hε
  refine ⟨_,hc w hw,fun t => he ?_⟩
  rw [dist_eq_norm] at hd ⊢
  rw [← map_sub]
  exact (hb _ _).trans_lt hd

lemma heat_max (t : ℝ) : e.heat et t = e.heat et (max t 0) := by
  unfold heat
  simp

theorem heat_continuous (v : e.Space) : Continuous (fun t => e.heat et t v) := by
  apply e.strong_of_packets (e.heat et) (e.heat_bound et)
  intro a
  let τ (p : ℝ × ℝ) := max p.1 0 + max p.2 0
  have hp (p : ℝ × ℝ) : 0 ≤ τ p := add_nonneg (le_max_right ..) (le_max_right ..)
  refine ((gap_continuous S a a).comp_continuous
    (show Continuous τ by unfold τ; fun_prop) hp).congr ?_
  intro p
  rw [Function.comp_apply,gap_eq _ _ _ (hp p),e.heat_max et p.1,e.heat_max et p.2,
    e.heat_vector et _ (le_max_right ..),e.heat_vector et _ (le_max_right ..),
    e.gram,Packet.combine_time _ _ et]

theorem spatial_continuous (v : e.Space) : Continuous (fun d => e.spatial et d v) := by
  let T := fun d => (e.spatial et d).toLinearIsometry.toContinuousLinearMap
  apply e.strong_of_packets T (fun d w => (e.spatial et d).norm_map w |>.le)
  intro a
  let τ (p : Space3 × Space3) := step p.2 - reflect (step p.1)
  have hp (p : Space3 × Space3) : 0 ≤ τ p 0 := by simp [τ]
  have hc : Continuous τ := (step_continuous.comp continuous_snd).sub
    (reflect.continuous.comp (step_continuous.comp continuous_fst))
  refine ((translated_continuous S a a).comp_continuous hc hp).congr ?_
  intro p
  change _ = ⟪e.spatial et p.1 (e.vector a),e.spatial et p.2 (e.vector a)⟫_ℂ
  rw [Function.comp_apply,translated_eq _ _ _ (hp p),e.spatial_vector,e.spatial_vector,e.gram]
  exact (a.combine a et _ _ le_rfl le_rfl).symm

theorem spatial_add (b d : Space3) (v : e.Space) :
    e.spatial et (b+d) v = e.spatial et b (e.spatial et d v) := by
  let T := fun d => (e.spatial et d).toLinearIsometry.toContinuousLinearMap
  have h : T (b+d) = (T b).comp (T d) := by
    apply e.heat_ext
    intro a
    change e.spatial et (b+d) (e.vector a) = e.spatial et b (e.spatial et d (e.vector a))
    rw [e.spatial_vector,e.spatial_vector,e.spatial_vector,Packet.across_add]
  exact DFunLike.congr_fun h v

theorem spatial_zero (v : e.Space) : e.spatial et 0 v = v := by
  have h : (e.spatial et 0).toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ _ := by
    apply e.heat_ext
    intro a
    change e.spatial et 0 (e.vector a) = e.vector a
    rw [e.spatial_vector,Packet.across_zero]
  exact DFunLike.congr_fun h v

end TensorOS.E2
