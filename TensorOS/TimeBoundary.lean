module

public import TensorOS.ParallelTime

@[expose] public section

/-!
# An intrinsic tempered boundary of the joint time continuation

Compare two directions using their sum. The uniform linear error
estimate on parallel rays controls the loss when the base height
approaches the boundary at the same rate as the ray parameter.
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

lemma Continues.compare (h : Continues a G) (hu : StrictMono u) (hw : StrictMono w)
    (f : Test n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 < s → s ≤ 1 → 0 < t → t ≤ 1 →
      ‖pairing (wave G) f (s • up u + t • up w) -
        evaluate (wave G) (up w) f t‖ ≤ C*s := by
  let b (t : Ioc (0:ℝ) 1) := t.val • up w
  have hm (t) : b t ∈ Directions (afterFirst n) :=
    directions_smul (up_mem hw) t.property.1
  have hl (t) : ‖b t‖ ≤ ‖up w‖ := smul_norm_le t.property.1 t.property.2 _
  have hp (t) : Forward.Margin (afterFirst n) 0 (b t) := fun j hj => (hm t j hj).le
  have hr := HeightBounds.lifts h.height (up_mem hu) (norm_nonneg _) hl hp
  obtain ⟨C,hC,hb⟩ := ParallelRays.error hr (fun p => h.parallel hu (hp p.2)) f
    (b := fun p => pairing (wave G) f (b p.2)) (fun p => h.interior_limit f _ (hm p.2))
  refine ⟨C,hC,fun s t hs hu ht hv => ?_⟩
  have he := hb ((),⟨t,ht,hv⟩) s hs hu
  rw [evaluate_lift] at he
  exact he

lemma Continues.diagonal (h : Continues a G) (hu : StrictMono u) (hw : StrictMono w)
    (ht : FullTrace (wave G) (up w) T) :
    FullTrace (wave G) (up u + up w) T := by
  intro f
  obtain ⟨C,_,hb⟩ := h.compare hu hw f
  have h0 : Tendsto (fun s : ℝ => C*s) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using! (continuous_const.mul continuous_id).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0) (f := fun s => C*s)
  have he : Tendsto (fun s => evaluate (wave G) (up u + up w) f s -
      evaluate (wave G) (up w) f s) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [BoundaryPowers.small_heights] with s hs
    simpa only [evaluate,smul_add,Forward.pairing] using! hb s s hs.1 hs.2 hs.1 hs.2
  simpa using! he.add (ht f)

theorem Continues.common (h : Continues a G) (hu : StrictMono u) (hw : StrictMono w)
    (ht : FullTrace (wave G) (up u) T) : FullTrace (wave G) (up w) T := by
  obtain ⟨B,hb,_⟩ := h.boundary hw
  have e := h.diagonal hu hw hb
  rw [add_comm] at e
  rw [(h.diagonal hw hu ht).unique e]
  exact hb

def standard (n : ℕ) := fun i : Fin n => (i.val:ℝ)

lemma standard_strict (n : ℕ) : StrictMono (standard n) :=
  fun _ _ h => Nat.cast_lt.mpr h

def TimeTrace (G : FunctionAt n) (T : Functional n) : Prop :=
  ∀ u : Fin n → ℝ, StrictMono u → FullTrace (wave G) (up u) T

theorem Continues.tempered (h : Continues a G) : ∃! T, TimeTrace G T := by
  obtain ⟨T,hT,hu⟩ := h.boundary (standard_strict n)
  exact ⟨T,fun _ hw => h.common (standard_strict n) hw hT,
    fun _ hb => hu _ (hb _ (standard_strict n))⟩

theorem TimeTrace.energy (t : TimeTrace G T) (h : Continues a G)
    (hu : StrictMono u) :
    Carriers.OnCompact (Forward.halfspace (up u)) (relative T) :=
  (h.ray hu).halfspace (h.far _ (up_mem hu)) (t _ hu)

end Chronos

end TensorOS
