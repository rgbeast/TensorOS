module

public import TensorOS.VectorLimits

@[expose] public section

/-!
# A Hilbert-valued holomorphy test on the Gram kernel

Local uniform convergence is obtained by projecting onto finite spans
containing the value at the center of the chosen neighborhood.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace VectorLimits
open scoped Classical
variable {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : Set X} {v : X → H}

def frame (v : X → H) (s : Finset U) := Submodule.span ℂ ((fun x : U => v x) '' (s : Set U))

instance frameFinite (v : X → H) (s : Finset U) : FiniteDimensional ℂ (frame v s) :=
  Module.Finite.span_of_finite ℂ (s.finite_toSet.image _)

lemma test_frame (hd : ∀ y ∈ U, DifferentiableOn ℂ (fun x => ⟪v y,v x⟫_ℂ) U)
    (s : Finset U) {w : H} (hw : w ∈ frame v s) :
    DifferentiableOn ℂ (fun x => ⟪w,v x⟫_ℂ) U := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y,_,rfl⟩ := hw
    exact hd y y.property
  | zero => simp
  | add a b _ _ ha hb => simpa only [inner_add_left] using! ha.add hb
  | smul c a _ ha => simpa only [inner_smul_left] using! ha.const_mul (conj c)

lemma proj_diff (hd : ∀ y ∈ U, DifferentiableOn ℂ (fun x => ⟪v y,v x⟫_ℂ) U)
    (s : Finset U) : DifferentiableOn ℂ ((frame v s).starProjection ∘ v) U := by
  let K := frame v s
  let b := stdOrthonormalBasis ℂ K
  have he : (K.starProjection ∘ v) =
      fun x => ∑ i, ⟪(b i : H), v x⟫_ℂ • (b i : H) := by
    funext x
    have hm := congrArg K.subtype (b.sum_repr (K.orthogonalProjectionOnto (v x)))
    rw [map_sum] at hm
    simpa only [Function.comp_apply,Submodule.starProjection_apply,Submodule.subtype_apply,map_smul, OrthonormalBasis.repr_apply_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using hm.symm
  rw [he]
  exact DifferentiableOn.fun_sum fun i _ =>
    (test_frame hd s (b i).property).smul (differentiableOn_const _)

omit [NormedSpace ℂ X] in
lemma proj_limit (hc : ContinuousOn v U) :
    TendstoLocallyUniformlyOn (fun s : Finset U => (frame v s).starProjection ∘ v) v atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he x hx
  let a : U := ⟨x,hx⟩
  refine ⟨_,(hc x hx).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (v x) (half_pos he)),?_⟩
  filter_upwards [eventually_ge_atTop ({a} : Finset U)] with s hs z hz
  have hm : v x ∈ frame v s := Submodule.subset_span ⟨a,hs (Finset.mem_singleton_self a),rfl⟩
  let P := (frame v s).starProjection
  have hp : P (v x) = v x := Submodule.starProjection_eq_self_iff.mpr hm
  have hu : dist (v z) (v x) < ε/2 := hz
  have hb : dist (P (v z)) (v x) ≤ dist (v z) (v x) := by
    conv_lhs => rhs; rw [← hp]
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact Submodule.norm_starProjection_apply_le _ _
  change dist (v z) (P (v z)) < ε
  linarith [dist_triangle (v z) (v x) (P (v z)),dist_comm (v x) (P (v z))]

theorem gram_differentiable [ProperSpace X] [CompleteSpace H] (ho : IsOpen U)
    (hc : ContinuousOn v U) (hd : ∀ y ∈ U, DifferentiableOn ℂ (fun x => ⟪v y,v x⟫_ℂ) U) :
    DifferentiableOn ℂ v U :=
  (derivative_limit ho (proj_diff hd) (proj_limit hc)).1

end VectorLimits

end TensorOS
