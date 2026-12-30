module

public import TensorOS.GappedReconstruction

@[expose] public section

/-!
# A common variational formula for the energy threshold

One connected autocorrelation ratio per packet suffices. Zero
fluctuations give zero by the convention for division in the reals.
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
open ComponentData (Kernels WightmanAxioms)
open JointVacuum (Model)
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ}
variable {B : Kernels r}
open scoped ENNReal

namespace Threshold

def ratio (S : Distributions r) (s : ℝ) (a : Packet r) :=
  (connected S s a a).re / (connected S 0 a a).re

def values (S : Distributions r) (s : ℝ) :=
  insert 0 (ratio S s '' {a : Packet r | PacketGrid.selected a})

def envelope (S : Distributions r) (s : ℝ) := sSup (values S s)

lemma nonempty (S : Distributions r) (s : ℝ) : (values S s).Nonempty :=
  ⟨0,mem_insert _ _⟩

lemma decreases (h : Basic S) (hs : 0 < s) (a : Packet r) :
    (connected S s a a).re ≤ (connected S 0 a a).re := by
  simp only [connected,Complex.sub_re,gap_zero]
  exact sub_le_sub ((Complex.re_le_norm _).trans
    (E2.gap_diagonal h.positive h.invariance.translation a hs)) le_rfl

lemma ratio_le (h : Basic S) (hs : 0 < s) (a : Packet r) {d : ℝ} (hd : 0 ≤ d) :
    ratio S s a ≤ d ↔ (connected S s a a).re ≤ d * (connected S 0 a a).re := by
  have hz : 0 ≤ (connected S 0 a a).re := by
    rw [← E2.fluctuation_norm h.positive h.normalized]
    exact sq_nonneg _
  rcases hz.eq_or_lt with he|ht
  · have hl := (decreases h hs a).trans_eq he.symm
    simp only [ratio,← he,div_zero,mul_zero,iff_of_true hd hl]
  exact div_le_iff₀ ht

lemma bounded (h : Basic S) (hs : 0 < s) : ∀ x ∈ values S s, x ≤ 1 := by
  rintro x (rfl|⟨a,_,rfl⟩)
  · exact zero_le_one
  apply (ratio_le h hs a zero_le_one).mpr
  rw [one_mul]
  exact decreases h hs a

theorem bounds (h : Basic S) (hs : 0 < s) :
    0 ≤ envelope S s ∧ envelope S s ≤ 1 :=
  ⟨le_csSup ⟨1,bounded h hs⟩ (mem_insert _ _),csSup_le (nonempty S s) (bounded h hs)⟩

theorem grid_iff (h : Basic S) (hs : 0 < s) (μ : ℝ) :
    GridGap S s μ ↔ envelope S s ≤ Real.exp (-(s*μ)) := by
  have hd := (Real.exp_pos (-(s*μ))).le
  constructor
  · intro g
    apply csSup_le (nonempty S s)
    rintro _ (rfl|⟨a,ha,rfl⟩)
    · exact hd
    exact (ratio_le h hs _ hd).mpr (g a ha)
  · intro g a ha
    exact (ratio_le h hs a hd).mp ((le_csSup ⟨1,bounded h hs⟩
      (mem_insert_of_mem _ (mem_image_of_mem _ ha))).trans g)

end Threshold

end TensorOS
