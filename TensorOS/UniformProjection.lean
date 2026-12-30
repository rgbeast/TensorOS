module

public import TensorOS.TimeProjection

@[expose] public section

/-!
# A configuration-independent lower bound for a projection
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
open MeasureTheory
namespace Separated
variable {n : ℕ} {x : Events n} {δ : ℝ}
open Metric
variable {ι : Type} [Fintype ι]

def visible (ι : Type) : Set (ℝ × (ι → Point)) :=
  {p | ∃ U : Mat, Rotation U ∧ ∀ i, p.1 < |(U *ᵥ p.2 i) 0|}

lemma visible_open : IsOpen (visible ι) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨U,hU,h⟩
  have he : ∀ᶠ q in 𝓝 p, ∀ i, q.1 < |(U *ᵥ q.2 i) 0| := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun q : ℝ × (ι → Point) => |(U *ᵥ q.2 i) 0|) := by
      simp only [mulVec,dotProduct]
      fun_prop
    exact (isOpen_lt continuous_fst hc).eventually_mem (h i)
  exact he.mono fun _ hh => ⟨U,hU,hh⟩

lemma uniform_unit (ι : Type) [Fintype ι] :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ w : ι → Point, (∀ i, ‖w i‖ = 1) →
      ∃ U : Mat, Rotation U ∧ ∀ i, c < |(U *ᵥ w i) 0| := by
  let K := univ.pi (fun _ : ι => sphere (0:Point) 1)
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hu : {(0:ℝ)} ×ˢ K ⊆ visible ι := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    rw [show t = 0 from ht]
    have hz (j : ι) : w j ≠ 0 := by
      have h : ‖w j‖ = 1 := by simpa [mem_sphere] using! hw j (mem_univ _)
      exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
    obtain ⟨U,hU,h⟩ := distinct w hz Finset.univ
    exact ⟨U,hU,fun i => abs_pos.mpr (h i (Finset.mem_univ i))⟩
  obtain ⟨V,Y,ho,_,hV,hY,h⟩ := generalized_tube_lemma isCompact_singleton hk visible_open hu
  obtain ⟨c,hc,hc',hv⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (eventually_nhdsWithin_of_eventually_nhds ((ge_mem_nhds zero_lt_one :
      ∀ᶠ c : ℝ in 𝓝 0, c ≤ 1).and (ho.eventually_mem (hV (mem_singleton _)))))).exists
  refine ⟨c,hc,hc',fun w hw => ?_⟩
  have hw' : w ∈ K := fun i _ => by simp [hw]
  exact h (show (c,w) ∈ V ×ˢ Y from ⟨hv,hY hw'⟩)

def normalized (x : Point) : Point := if x = 0 then time 1 else ‖x‖⁻¹ • x

lemma normalized_unit (x : Point) : ‖normalized x‖ = 1 := by
  unfold normalized
  split
  · have h : time 1 = Pi.single (0 : Fin 4) (1:ℝ) := by
      funext i; simp [time,Pi.single_apply]
    rw [h,Pi.norm_single,norm_one]
  next h =>
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem uniform (ι : Type) [Fintype ι] :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ w : ι → Point,
      ∃ U : Mat, Rotation U ∧ ∀ i, c * ‖w i‖ ≤ |(U *ᵥ w i) 0| := by
  obtain ⟨c,hc,hu,h⟩ := uniform_unit ι
  refine ⟨c,hc,hu,fun w => ?_⟩
  obtain ⟨U,hU,he⟩ := h (normalized ∘ w) fun _ => normalized_unit _
  refine ⟨U,hU,fun i => ?_⟩
  by_cases hi : w i = 0
  · simp [hi]
  have hp := norm_pos_iff.mpr hi
  have hh := he i
  rw [Function.comp_apply,normalized,ite_eq_right hi,mulVec_smul,Pi.smul_apply,
    smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < ‖w i‖⁻¹),← div_eq_inv_mul] at hh
  exact ((lt_div_iff₀ hp).mp hh).le

end Separated

end TensorOS
