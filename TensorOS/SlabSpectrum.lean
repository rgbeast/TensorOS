module

public import TensorOS.SlabMotions
public import TensorOS.TimeIntertwining
public import TensorOS.CoreReconstruction

@[expose] public section

/-!
# Clustering and spectral gap from single real slab products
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

open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {X : Distributions r} {P : Data r}
variable {B : Kernels r} {s μ : ℝ}

def signal (P : Data r) (s : ℝ) (a : Chain r) :=
  (gram P a (a.later (le_max_right s 0)) -
    conj (gram P (empty r) a) * gram P (empty r) a).re

def SlabSmall (P : Data r) (s : ℝ) :=
  ∀ (a : Chain r) (j : ℕ), ∃ k : ℕ, signal P (k*s) a < 1/((j:ℝ)+1)

def SlabGap (P : Data r) (s μ : ℝ) :=
  ∀ a : Chain r, signal P s a ≤ Real.exp (-(s*μ)) * signal P 0 a

lemma signal_eq (a : Chain r) (hs : 0 ≤ s) :
    signal (restrict X) s a = (connected X s a.packet a.packet).re := by
  simp only [signal,gram_restrict,empty_packet,empty_left,Chain.later_packet,
    connected,gap_eq X a.packet a.packet hs,max_eq_left hs]

theorem small_iff (h : Basic X) (hs : 0 < s) : SlabSmall (restrict X) s ↔ E4 X := by
  let e : E2 X := h.positive
  let et : E1a X := h.invariance.translation
  rw [← e.fixed_cluster et h.normalized h.invariance h.symmetry,e.total_fixed_iff et (total e) hs]
  simp only [SlabSmall,signal_eq _ (mul_nonneg (Nat.cast_nonneg _) hs.le),
    e.residual_packet et h.normalized _ (mul_nonneg (Nat.cast_nonneg _) hs.le)]

theorem grid_iff (h : Basic X) (hs : 0 < s) : SlabGap (restrict X) s μ ↔ GridGap X s μ := by
  let e : E2 X := h.positive
  let et : E1a X := h.invariance.translation
  rw [← e.packet_step_iff et h.normalized hs,e.total_step_iff et (total e) hs
    (fun a k => ⟨a.later (s := k*s/2) (by positivity),by
      rw [Chain.later_packet,e.heat_vector et _ (by positivity)]⟩)]
  have hz (a : Packet r) :
      ‖e.residual et 0 (e.vector a)‖^2 = (connected X 0 a a).re :=
    by simpa only [zero_div] using e.residual_packet et h.normalized a le_rfl
  simp only [SlabGap,signal_eq _ hs.le,signal_eq _ le_rfl,
    e.residual_packet et h.normalized _ hs.le,hz]

theorem energy_iff (b : FullBoundary X B) (w : WightmanAxioms B) (hs : 0 < s) (μ : ℝ) :
    EnergyGap w μ ↔ SlabGap (restrict X) s μ :=
  (b.gap w hs μ).trans (grid_iff (b.axioms w).1.basic hs).symm

theorem gap_reconstruction (a : Axioms P) (g : SlabGap P s μ) (hs : 0 < s) (hm : 0 < μ) :
    ∃! X : Distributions r, @Eq (Data r) (restrict X) P ∧ Euclidean X ∧ OriginalGrowth X ∧
      ∃! B : Kernels r, FullBoundary X B ∧ OutputGrowth B ∧
        ∃ w : WightmanAxioms B, EnergyGap w μ := by
  obtain ⟨Y,⟨he,h,gr⟩,_⟩ := extension_iff.mp a
  have ge := (grid_iff h hs).mp (show SlabGap (restrict Y) s μ by rw [he]; exact g)
  have hy := h.gapped ge hs hm
  obtain ⟨B,⟨b,w,hb⟩,_⟩ := tensor_os_original hy gr
  exact ⟨Y,⟨he,hy,gr,B,⟨b,hb,w,(b.gap w hs μ).mpr ge⟩,fun _ hh => hh.1.unique b⟩,
    fun _ hz => restrict_injective (hz.1.trans he.symm)⟩

end TensorOS.CompactOS
