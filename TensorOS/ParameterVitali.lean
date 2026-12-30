module

public import TensorOS.JointTimes

@[expose] public section

/-!
# Joint continuity of a holomorphic family from a determining real slice
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
open NormalFamily Metric
variable {X Z : Type} [TopologicalSpace X] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [ProperSpace Z] {U E : Set Z}

omit [NormedSpace ℂ Z] [ProperSpace Z] in
lemma parametric_bounds {G : X → Z → ℂ} (ho : IsOpen U) {b : X → Z → ℝ}
    (hc : ∀ x z, z ∈ U → ContinuousAt (Function.uncurry b) (x,z))
    (hb : ∀ x z, z ∈ U → ‖G x z‖ ≤ b x z) (x : X) :
    Bounds G (𝓝 x) U := by
  intro z hz
  have he := (hc x z hz).eventually (gt_mem_nhds (lt_add_one (b x z)))
  rw [nhds_prod_eq] at he
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp he
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (ho.mem_nhds hz) hq)
  refine ⟨r,hr,fun v hv => (hs hv).1, b x z + 1,?_⟩
  filter_upwards [hp] with y hy v hv
  exact (hb y v (hs hv).1).trans (le_of_lt (h hy (hs hv).2))

theorem parametric_continuity {G : X → Z → ℂ} (ho : IsOpen U) (hd : Determines U E)
    (hg : ∀ x, DifferentiableOn ℂ (G x) U)
    (hb : ∀ x, Bounds G (𝓝 x) U)
    (hc : ∀ z ∈ E, Continuous (fun x => G x z))
    {x : X} {z : Z} (hz : z ∈ U) :
    ContinuousAt (Function.uncurry G) (x,z) := by
  let L := 𝓝 (x,z)
  let F := fun u : X × Z => G u.1
  have h : Bounds F L U := by
    intro w hw
    obtain ⟨r,hr,hs,C,he⟩ := hb x w hw
    refine ⟨r,hr,hs,C,?_⟩
    filter_upwards [(continuous_fst.tendsto (x,z)).eventually he] with y hy
    exact hy
  have hu := h.vitali ho (fun _ => hg _) hd (hg x)
    (fun w hw => (hc w hw).continuousAt.tendsto.comp
      (continuous_fst.tendsto (x,z)))
  have hs : Tendsto Prod.snd L (𝓝[U] z) := by
    rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hz)]
    exact continuous_snd.tendsto _
  exact hu.tendsto_comp ((hg x).continuousOn _ hz) hz hs

namespace Newton
variable {ι : Type} [Fintype ι]

lemma real_determines (ι : Type) [Fintype ι] :
    Determines (times ι) (Set.range fun j : ι → ℕ => asComplex (sample ∘ j)) := by
  constructor
  · rintro _ ⟨j,rfl⟩ i
    exact right_real.mpr (sample_pos _)
  intro f g hf hg he z hz
  exact free_complex hf hg (fun j => he (Set.mem_range_self j)) Finset.univ z hz
    (fun i hi => (hi (Finset.mem_univ i)).elim)

lemma factor_continuous (d : ℕ) {z : ℂ} (hz : z ∈ right) : ContinuousAt (factor d) z := by
  have he : z.re ≠ 0 := ne_of_gt hz
  unfold factor
  fun_prop (disch := assumption)

end Newton

end TensorOS
