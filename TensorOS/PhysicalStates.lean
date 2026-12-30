module

public import TensorOS.PacketContinuity
public import TensorWightman.GramGap

@[expose] public section

/-!
# The physical vector assigned to an arbitrary positive-time word

The calculation with reflected tensor labels generalizes the rational
sample formula of TensorWightman/GramLimits.lean (v1.0.0).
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
open scoped InnerProductSpace
open Fields (basis)
open ComponentData (Kernels WightmanAxioms)
open EuclideanStates (Sample Windows configuration)
open Multi (Config Upper pack)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {S : Distributions r} {A : Schwinger r}
    {B : Kernels r} {F : AnalyticData.Family r} {V : Windows (Index r)}

def Word.insertions (a : Word r) : Config r :=
  pack (basis ∘ a.labels) (Forward.asFour _ a.config)

theorem Word.upper (a : Word r) : Upper a.insertions :=
  Multi.strict_upper _ (positiveTimes_iff.mp a.positive)

lemma sample_insertions (s : Sample V) : (sampleWord s).insertions = configuration s := by
  simp only [Word.insertions,sampleWord,ofChamber,configuration]
  exact congrArg (pack _) ((Forward.asFour _).apply_symm_apply _)

namespace Physical
open Multi Reconstruction JointVacuum
variable (h : WightmanAxioms B)

def vector (a : Word r) : h.reconstruct.Space := h.osVector a.insertions

theorem total : Last.Total (vector h) := by
  apply Reeh.total_of_inner
  intro v hv
  apply (h.sampled_total (fun _ => EuclideanStates.allTimes _)).test
  intro s
  rw [← sample_insertions,← inner_conj_symm]
  exact (congrArg conj (hv (sampleWord s))).trans (map_zero _)

theorem laplace (a b : Word r) :
    ⟪vector h a,vector h b⟫_ℂ =
      ComponentData.laplace B (Wightman.Multiplet.reflected (Lists.Cut.atLength a.size b.size)
        (basis ∘ a.labels) (basis ∘ b.labels))
        ((Lists.Cut.atLength a.size b.size).fuse (delta _ (Forward.asFour _ a.config))
          (delta _ (Forward.asFour _ b.config))) := by
  have ha := positiveTimes_iff.mp a.positive
  have hb := positiveTimes_iff.mp b.positive
  have hw := TensorExample.translations h.words
  rw [vector,vector,ComponentData.WightmanAxioms.osVector,ComponentData.WightmanAxioms.osVector,
    Word.insertions,Word.insertions,h.fields.os_pack hw _ ha,h.fields.os_pack hw _ hb]
  erw [← h.fields.time (Lists.Cut.atLength _ _) hw (basis ∘ a.labels) (basis ∘ b.labels)
    ha hb,h.reading]

theorem gram (hr : AnalyticData.Represents F B) (a b : Word r) :
    ⟪vector h a,vector h b⟫_ℂ = pointForm (euclideanTrace F) a b := by
  let c := Lists.Cut.atLength a.size b.size
  let i := c.join a.labels b.labels
  have ha := positiveTimes_iff.mp a.positive
  have hb := positiveTimes_iff.mp b.positive
  have hm := wick_mem.mpr (glue_ordered a.positive b.positive)
  rw [wick_asFour,asFour_glue] at hm
  rw [laplace,ComponentData.reflected_laplace,trace_form]
  exact congrArg (ComponentData.reflectionPhase a.labels b.labels * ·)
    (((hr i).agrees hm).trans
      (Forward.reflected_value (h.kinematics.invariant i) (h.tails i) c ha hb)).symm

end Physical

end TensorOS
