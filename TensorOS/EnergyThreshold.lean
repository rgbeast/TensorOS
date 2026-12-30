module

public import TensorOS.GapRatio

@[expose] public section

/-!
# The sharp endpoint, including the vacuum-only case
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

/-- The largest allowed gap in the energy variable. The value infinity
corresponds to absence of all positive energies after reconstruction. -/
def energy (S : Distributions r) (s : ℝ) : ℝ≥0∞ :=
  if envelope S s = 0 then ⊤ else ENNReal.ofReal (-Real.log (envelope S s) / s)

theorem energy_iff (h : Basic S) (hs : 0 < s) (μ : ℝ) :
    GridGap S s μ ↔ ENNReal.ofReal μ ≤ energy S s := by
  rw [grid_iff h hs,energy]
  obtain ⟨ha,hb⟩ := bounds h hs
  split
  · next he => rw [he]; exact iff_of_true (Real.exp_pos _).le le_top
  · next he =>
      have hp : 0 < envelope S s := lt_of_le_of_ne ha (Ne.symm he)
      rw [ENNReal.ofReal_le_ofReal_iff
        (div_nonneg (neg_nonneg.mpr (Real.log_nonpos ha hb)) hs.le),
        le_div_iff₀ hs,← Real.log_le_iff_le_exp hp]
      constructor <;> intro hf <;> linarith

theorem envelope_eq (h : Basic S) (hs : 0 < s) {m : ℝ} (hm : 0 ≤ m)
    (he : energy S s = ENNReal.ofReal m) :
    envelope S s = Real.exp (-(s*m)) := by
  obtain ⟨ha,hb⟩ := bounds h hs
  unfold energy at he
  split at he
  · exact False.elim (ENNReal.ofReal_ne_top he.symm)
  · next hn =>
      have ht := congrArg ENNReal.toReal he
      rw [ENNReal.toReal_ofReal (div_nonneg (neg_nonneg.mpr (Real.log_nonpos ha hb)) hs.le),
        ENNReal.toReal_ofReal hm,div_eq_iff hs.ne'] at ht
      rw [show -(s*m) = Real.log (envelope S s) by linarith,
        Real.exp_log (lt_of_le_of_ne ha (Ne.symm hn))]

theorem physical (b : FullBoundary S B) (w : WightmanAxioms B) (hs : 0 < s) (μ : ℝ) :
    EnergyGap w μ ↔ ENNReal.ofReal μ ≤ energy S s :=
  (b.gap w hs μ).trans (energy_iff (b.axioms w).1.basic hs μ)

theorem in_model (b : FullBoundary S B) (w : WightmanAxioms B)
    {M : Model (TensorLabels.Space r)} (hw : ComponentData.Represents B M)
    (hs : 0 < s) (μ : ℝ) :
    M.data.J.projection {p | p 3 ∈ Ioo 0 μ} = 0 ↔ ENNReal.ofReal μ ≤ energy S s :=
  (b.model_gap w hw hs μ).trans (energy_iff (b.axioms w).1.basic hs μ)

lemma le_of_thresholds {x y : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal t ≤ x → ENNReal.ofReal t ≤ y) : x ≤ y := by
  by_contra! he
  obtain ⟨z,hz,ht⟩ := exists_between he
  have ha : 0 < z := bot_le.trans_lt hz
  have hb : z < ⊤ := ht.trans_le le_top
  have hh := h z.toReal (ENNReal.toReal_pos ha.ne' hb.ne)
  rw [ENNReal.ofReal_toReal hb.ne] at hh
  exact hz.not_ge (hh ht.le)

end Threshold

end TensorOS
