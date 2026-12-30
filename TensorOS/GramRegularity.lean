module

public import TensorOS.GramMajorant
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

/-!
# Real analyticity of Hilbert-valued maps from scalar inner products
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Real NNReal ENNReal InnerProductSpace

namespace TensorOS.Gram

variable {ι J : Type} [Fintype ι] {n : ℕ}

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The moment estimate kills the kernel of the map into the auxiliary space.
Extend to the closed span, then precompose with the orthogonal projection. -/
theorem factor {D : Type} [AddCommGroup D] [Module ℝ D] (f : D →ₗ[ℝ] H) (g : D →ₗ[ℝ] G)
    (h : ∃ C : ℝ, ∀ v, ‖f v‖ ≤ C * ‖g v‖) : ∃ L : G →L[ℝ] H, ∀ v, L (g v) = f v := by
  let K := (LinearMap.range g).topologicalClosure
  let e := g.codRestrict K (fun x => subset_closure (LinearMap.mem_range_self g x))
  have hd : DenseRange e := by
    exact ((denseRange_inclusion_iff (subset_closure (s := range g))).2 subset_rfl).comp
      (rangeFactorization_surjective (f := g)).denseRange (continuous_inclusion subset_closure)
  let : CompleteSpace K := (LinearMap.range g).isClosed_topologicalClosure.completeSpace_coe
  refine ⟨(f.extendOfNorm e).comp K.orthogonalProjectionOnto,fun x => ?_⟩
  change f.extendOfNorm e (K.orthogonalProjectionOnto (e x)) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact LinearMap.extendOfNorm_eq hd h x

theorem factor_family (a : J → H) (b : J → G) {C : ℝ}
    (h : ∀ (s : Finset J) (c : J → ℝ), ‖∑ j ∈ s, c j • a j‖ ≤ C * ‖∑ j ∈ s, c j • b j‖) :
    ∃ L : G →L[ℝ] H, ∀ j, L (b j) = a j := by
  obtain ⟨L,hL⟩ := factor (Finsupp.linearCombination ℝ a)
    (Finsupp.linearCombination ℝ b) ⟨C,fun c => by
      simpa only [Finsupp.linearCombination_apply,Finsupp.sum] using h c.support c⟩
  exact ⟨L,fun j => by simpa using hL (Finsupp.single j 1)⟩

theorem analytic_zero {v : V ι → H} (h : AnalyticAt ℝ (kernel v) 0) : AnalyticAt ℝ v 0 := by
  obtain ⟨d,C,hd,hc⟩ := scale h
  obtain ⟨L,hL⟩ := factor_family (fun x : neighborhood ι => v (d • x.val))
    (fun x => feature x.val) (hc _ id)
  let r : V ι →L[ℝ] V ι := d⁻¹ • ContinuousLinearMap.id ℝ _
  have ha := (analytic_feature (ι := ι)).comp_of_eq (r.analyticAt 0) (map_zero r)
  apply ((L.analyticAt _).comp ha).congr
  have ht : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [map_zero] using r.continuous.tendsto 0
  filter_upwards [ht (near_zero ι)] with x hx
  change L (feature (r x)) = v x
  have he : d • r x = x := smul_inv_smul₀ hd.ne' x
  exact (hL ⟨r x,hx⟩).trans (congrArg v he)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Joint analyticity is required only at the chosen diagonal point. -/
theorem analytic {v : E → H} {x : E} (h : AnalyticAt ℝ (kernel v) (x,x)) :
    AnalyticAt ℝ v x := by
  let e := (Module.finBasis ℝ E).equivFunL
  let F := fun y => x + e.symm y
  have hf : AnalyticAt ℝ F 0 := analyticAt_const.add (e.symm.toContinuousLinearMap.analyticAt 0)
  have hf₀ : F 0 = x := by simp [F]
  have ha : AnalyticAt ℝ (kernel (v ∘ F)) 0 := by
    let Z := V (Fin (Module.finrank ℝ E))
    have h₁ := hf.comp_of_eq ((ContinuousLinearMap.fst ℝ Z Z).analyticAt 0) (map_zero _)
    have h₂ := hf.comp_of_eq ((ContinuousLinearMap.snd ℝ Z Z).analyticAt 0) (map_zero _)
    exact h.comp_of_eq (h₁.prod h₂) (Prod.ext hf₀ hf₀)
  have hb : AnalyticAt ℝ (fun y => e (y-x)) x :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  simpa [Function.comp_def,F] using (analytic_zero ha).comp_of_eq hb (by simp)

theorem analytic_complex {Y : Type} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] {v : E → Y} {x : E}
    (h : AnalyticAt ℝ (fun z : E × E => ⟪v z.1,v z.2⟫_ℂ) (x,x)) :
    AnalyticAt ℝ v x := by
  let : InnerProductSpace ℝ Y := InnerProductSpace.complexToReal
  exact analytic ((Complex.reCLM.analyticAt _).comp h)

end TensorOS.Gram
