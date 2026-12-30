module

public import TensorOS.BoostDirection

@[expose] public section

/-!
# The forward cone from the time half-spaces in boosted frames

Generalized from the finite subcover argument in TensorWightman v1.0.0,
ForwardSpectrum. One common boost is used at all sites, and a single
gap is isolated by testing at a limit of ordered heights.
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
open scoped InnerProductSpace RealInnerProductSpace
namespace Boost
variable {n : ℕ} {T : Functional n} {p : Points n} {u : Fin n → ℝ}

def Positive (p : Points n) : Prop := ∀ b : Space3, ∀ u : Fin n → ℝ, StrictMono u →
  p ∈ Forward.halfspace (change b n (up u))

lemma Positive.weak (h : Positive p) (b : Space3) (hu : Monotone u) :
    p ∈ Forward.halfspace (change b n (up u)) := by
  let w := Chronos.standard n
  have hm {t : ℝ} (ht : 0 < t) : StrictMono (u + t • w) :=
    fun _ _ hij => add_lt_add_of_le_of_lt (hu hij.le)
      (mul_lt_mul_of_pos_left (Chronos.standard_strict n hij) ht)
  let v := change b n (up u)
  let z := change b n (up w)
  have ht : Tendsto (fun t : ℝ => v + t • z) (𝓝[>] 0) (𝓝 v) := by
    simpa [ContinuousWithinAt] using! ((continuous_const.add
      (continuous_id.smul continuous_const)).continuousWithinAt (x := (0:ℝ))
      (s := Ioi 0) (f := fun t => v + t • z))
  have hc : Continuous (fun y => (Forward.height n y p).re) :=
    Complex.continuous_re.comp ((Forward.height n).continuous.clm_apply continuous_const)
  apply le_of_tendsto ((hc.tendsto _).comp ht)
  filter_upwards [self_mem_nhdsWithin] with t h'
  have e := h b _ (hm h')
  rw [Chronos.up_add,Chronos.up_smul,map_add,_root_.map_smul] at e
  exact e

theorem Positive.carrier (h : Positive p) : p ∈ Forward.carrier (afterFirst n) := by
  have hp (k : Fin n) : future (p k) := by
    apply boosted_nonnegative
    intro b
    have h' := (jump_test b k 1).mp (h.weak b (jump_mono k fun _ => zero_le_one))
    rwa [one_mul] at h'
  refine ⟨hp,fun k hk => ?_⟩
  have h' := (jump_test 0 k (-1)).mp (h.weak 0 (jump_mono k fun e => (hk e).elim))
  rw [zero_boost,neg_one_mul,neg_nonneg] at h'
  apply Last.pos.injective
  rw [map_zero]
  exact Last.zero_of_time_zero ((Last.pos_future _).mpr (hp k)) (le_antisymm h' (hp k).1)

theorem spectral (h : ∀ b : Space3, ∀ u : Fin n → ℝ, StrictMono u →
    Carriers.OnCompact (Forward.halfspace (change b n (up u))) (relative T)) :
    Supported (afterFirst n) T := by
  intro f hf hz
  let ι := Space3 × {u : Fin n → ℝ // StrictMono u}
  let B (i : ι) := Forward.halfspace (change i.1 n (up i.2.val))
  have hc (i : ι) : IsClosed (B i) := halfspace_closed _
  have ho (i : ι) := (hc i).isOpen_compl
  have hu : tsupport ⇑f ⊆ ⋃ i : ι, (B i)ᶜ := by
    intro p hp
    by_contra e
    have hd : Positive p := fun b u h' => by
      by_contra hn
      exact e (mem_iUnion.mpr ⟨(b,⟨u,h'⟩),hn⟩)
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hz p hd.carrier)) hp
  obtain ⟨s,hs⟩ := (show IsCompact (tsupport ⇑f) from hf).elim_finite_subcover _ ho hu
  apply Insertion.all_inter s hc (fun i => h i.1 i.2.val i.2.property) f hf
  intro p hp
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro e
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hs e)
  exact he (hp i hi)

end Boost

end TensorOS
