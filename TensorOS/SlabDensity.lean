module

public import TensorOS.SlabCover
public import TensorOS.PacketGrid

@[expose] public section

/-!
# Approximation by linear combinations of products in disjoint slabs

The topology is the original Schwartz topology. This includes all
positive-time packets, with no common separation assumed.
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

namespace TensorOS.CompactOS
open MeasureTheory Separated Metric
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

lemma annihilator (a : Packet r) {W : Form a.size} (h : ∀ f ∈ span a.size, W f = 0) :
    W a.test = 0 := by
  have ht := ((W.continuous.comp continuous_subtype_val).tendsto
    (⟨a.test,a.support⟩ : SupportedTest a.size)).comp (shorten_limit a)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun t =>
    (compact_zero h (shorten a t).val (Carriers.compact _ _) (shorten a t).property).symm)

theorem in_closure (a : Packet r) :
    a.test ∈ closure (span a.size : Set (Test a.size)) := by
  by_contra hn
  let M := span a.size
  have hc : Convex ℝ (closure (M : Set (Test a.size))) := (M.restrictScalars ℝ).convex.closure
  obtain ⟨W,u,h,hx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hc isClosed_closure hn
  have h0 := h 0 (subset_closure M.zero_mem)
  have he := annihilator a (W := W) (by
    intro f hf
    by_contra hw
    have hy := h (((u:ℂ)/W f) • f) (subset_closure (M.smul_mem _ hf))
    rw [_root_.map_smul,smul_eq_mul,div_mul_cancel₀ _ hw] at hy
    exact (lt_irrefl u) hy)
  rw [he] at hx
  rw [map_zero] at h0
  exact (lt_irrefl _) (hx.trans h0)

theorem approximate (a : Packet r) :
    ∃ u : ℕ → Test a.size, (∀ k, u k ∈ span a.size) ∧ Tendsto u atTop (𝓝 a.test) := by
  let := JointVacuum.second_countable a.size
  let : SecondCountableTopology (Test a.size) :=
    (transport a.size).toHomeomorph.isEmbedding.secondCountableTopology
  exact mem_closure_iff_seq_limit.mp (in_closure a)

end TensorOS.CompactOS
