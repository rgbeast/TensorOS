module

public import TensorOS.WeightedStates

@[expose] public section

/-!
# Integrated reflection positivity for arbitrary Schwartz packets

Integrate at finite radius and pass to the limit on scalar matrix
entries. Absolute integrability of each entry follows from the full
flat pairing and the measure-preserving identification at the seam.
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : WightmanAxioms B)
open scoped InnerProductSpace
open Reconstruction (MatrixPositive)
open Metric

def kernel (a b : Packet r) (p : Events a.size × Events b.size) :=
  ⟪weighted h a p.1,weighted h b p.2⟫_ℂ

theorem entry_integrable (a b : Packet r) : Integrable (kernel h a b) := by
  have hi := ((seam_volume a.size b.size).integrable_comp_of_integrable
    ((moderate h (a.word b)).integrable (a.pair b))).const_mul (parity a.labels)
  exact hi.congr (ae_of_all _ fun p => (weighted_inner h a b p.1 p.2).symm)

theorem entry_integral (a b : Packet r) :
    (∫ p, kernel h a b p) = reflectedForm (construct h) a b := by
  rw [reflectedForm,construct_apply,← (seam_volume a.size b.size).integral_comp
    (seam a.size b.size).measurableEmbedding,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => weighted_inner h a b p.1 p.2)

def window (n : ℕ) (R : ℝ) := closedBall (0 : Events n) R

def vector (R : ℝ) (a : Packet r) : Space h :=
  ∫ x in window a.size R, weighted h a x

lemma local_integrable (R : ℝ) (a : Packet r) :
    IntegrableOn (weighted h a) (window a.size R) :=
  (weighted_cont h a).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem vector_inner (R : ℝ) (a b : Packet r) :
    ⟪vector h R a,vector h R b⟫_ℂ =
      ∫ p in window a.size R ×ˢ window b.size R, kernel h a b p := by
  have hi := local_integrable h R a
  have hj := local_integrable h R b
  have hk : Integrable (kernel h a b) (volume.prod volume) := entry_integrable h _ _
  change _ = ∫ p in _ ×ˢ _, kernel h a b p ∂(volume.prod volume)
  rw [setIntegral_prod _ hk.integrableOn]
  simp only [kernel,integral_inner hj]
  rw [vector,← inner_conj_symm,← integral_inner hi,← integral_conj,vector]
  exact integral_congr_ae (Eventually.of_forall (fun x => inner_conj_symm _ _))

theorem vector_limit (a b : Packet r) :
    Tendsto (fun R => ⟪vector h R a,vector h R b⟫_ℂ) atTop
      (𝓝 (reflectedForm (construct h) a b)) := by
  let t (R : ℝ) := window a.size R ×ˢ window b.size R
  have hm : Monotone t := fun _ _ hij =>
    Set.prod_mono (closedBall_subset_closedBall hij) (closedBall_subset_closedBall hij)
  have hu : ⋃ R, t R = univ := by
    apply eq_univ_of_forall
    intro p
    refine mem_iUnion.mpr ⟨max ‖p.1‖ ‖p.2‖,?_,?_⟩ <;> simp [window]
  have hl := tendsto_setIntegral_of_monotone (s := t)
    (fun _ => measurableSet_closedBall.prod measurableSet_closedBall)
    hm (entry_integrable h a b).integrableOn
  rw [hu,setIntegral_univ,entry_integral] at hl
  simpa only [vector_inner] using! hl

theorem positive (h : WightmanAxioms B) : E2 (construct h) := by
  intro α s a c
  refine MatrixPositive.limit (B := fun R a b => ⟪vector h R a,vector h R b⟫_ℂ)
    (L := atTop) ?_ (vector_limit h) s a c
  filter_upwards with R
  intro β u p d
  exact matrix_of_vectors (vector h R) (fun _ _ => rfl) u p d

theorem reality (h : WightmanAxioms B) : Reality (construct h) := by
  obtain ⟨_,hp,_⟩ := full h
  exact hp.reality (translation h) (positive h) (symmetry h)

end Reverse

end TensorOS
