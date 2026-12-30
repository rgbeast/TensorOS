module

public import TensorOS.FlatPairing
public import TensorOS.PatchDensity

@[expose] public section

/-!
# Flat tests are determined by compact tests in a cover of the distinct tuples

The subspace functional may be extended by Hahn–Banach to a distribution
supported on the coincidence diagonals. TensorWightman's flat support
theorem and a large radius cutoff remove that distribution.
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
open scoped Forward
namespace Separated
variable {n : ℕ} {x : Events n} {δ C : ℝ} {N k : ℕ} {F : Events n → ℂ}
open Carriers
variable {W : ZeroTest n →L[ℂ] ℂ} {ι : Type} {U : ι → Set (Events n)}

lemma flat_cut (f : Test n) (hf : Flat f) (A : Set (Events n)) :
    Flat (cut A zero_lt_one f) := by
  intro k x hx
  apply norm_le_zero_iff.mp
  apply (norm_iteratedFDeriv_smul_le (Residual.cutoff_smooth A zero_lt_one)
    f.smooth' x (n := k) (mod_cast le_top)).trans
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  rw [show iteratedFDeriv ℝ (k-i) f.toFun x = 0 from hf _ _ hx,norm_zero,mul_zero]

lemma flat_truncate (f : ZeroTest n) (r : ℝ) :
    Flat (f.val - tail f.val r) :=
  (zeroDiagonal n).sub_mem f.property (flat_cut f.val f.property _)

lemma flat_annihilation (h : OnCompact (diagonals n) (Local.extension W)) :
    W = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [← Local.extension_apply W f]
  have ht : Tendsto (fun r : ℝ => f.val - tail f.val r) atTop (𝓝 f.val) := by
    simpa only [sub_zero] using! (tendsto_const_nhds (x := f.val)).sub (tail_small f.val)
  exact tendsto_nhds_unique (((Local.extension W).continuous.tendsto _).comp ht)
    (tendsto_const_nhds.congr fun r => (h.flat (compact f.val r) (flat_truncate f r)).symm)

lemma local_support (hc : ∀ j, U j ⊆ clear n)
    (hz : ∀ j, ∀ f : ZeroTest n, HasCompactSupport ⇑f.val → tsupport ⇑f.val ⊆ U j → W f = 0)
    (j : ι) : OnCompact (U j)ᶜ (Local.extension W) := by
  intro f hf hg
  have hs : tsupport ⇑f ⊆ U j := fun x hx => by
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hg x hn)) hx
  let b : ZeroTest n := ⟨f,flat_off fun _ h => hc _ (hs h)⟩
  exact (Local.extension_apply W b).trans (hz _ b hf hs)

/-- The index type may be infinite. The proof only uses finite subcovers. -/
theorem vanish (ho : ∀ j, IsOpen (U j)) (hc : ∀ j, U j ⊆ clear n)
    (hu : ∀ x : Events n, Injective x → ∃ j, x ∈ U j)
    (hz : ∀ j, ∀ f : ZeroTest n, HasCompactSupport ⇑f.val → tsupport ⇑f.val ⊆ U j → W f = 0) :
    W = 0 := by
  apply flat_annihilation
  intro f hf hg
  have hs : tsupport ⇑f ⊆ ⋃ j, U j := by
    intro x hx
    apply mem_iUnion.mpr
    apply hu
    by_contra he
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hg x (not_not.mp (mt off_diagonals.mp he)))) hx
  obtain ⟨s,he⟩ := (show IsCompact (tsupport ⇑f) from hf).elim_finite_subcover U ho hs
  apply Insertion.all_inter s (fun j => (ho j).isClosed_compl) (local_support hc hz) f hf
  intro x hx
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro hn
  obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (he hn)
  exact hx j hj hx'

theorem Moderate.recover (h : Moderate F) (ho : ∀ j, IsOpen (U j))
    (hc : ∀ j, U j ⊆ clear n) (hu : ∀ x : Events n, Injective x → ∃ j, x ∈ U j)
    (he : ∀ j, ∀ f : ZeroTest n, HasCompactSupport ⇑f.val → tsupport ⇑f.val ⊆ U j →
      W f = ∫ x, F x * f.val x) : W = h.pair := by
  apply sub_eq_zero.mp
  exact vanish ho hc hu fun j f hf hs => sub_eq_zero.mpr (he j f hf hs)

end Separated

end TensorOS
