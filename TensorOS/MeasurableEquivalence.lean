module

public import TensorOS.MeasurableFamilies

@[expose] public section

/-!
# The tensor correspondence is an isomorphism for the two evaluation sigma-algebras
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
open MeasureTheory Separated
open JointVacuum (JointTest)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {X : Type*} [MeasurableSpace X]
    {B : X → Kernels r} {S : X → Distributions r}

namespace Evaluation

abbrev EuclideanIndex (r : Tag → ℕ) := Σ n, (Fin n → Index r) × ZeroTest n
abbrev MinkowskiIndex (r : Tag → ℕ) := Σ n, (Fin n → Index r) × JointTest n

def euclidean (s : SchwingerRange r) (a : EuclideanIndex r) := s.val a.2.1 a.2.2
def minkowski (w : WightmanRange r) (a : MinkowskiIndex r) := w.val a.2.1 a.2.2

abbrev schwinger (r : Tag → ℕ) : MeasurableSpace (SchwingerRange r) :=
  MeasurableSpace.comap (euclidean (r := r)) inferInstance

abbrev wightman (r : Tag → ℕ) : MeasurableSpace (WightmanRange r) :=
  MeasurableSpace.comap (minkowski (r := r)) inferInstance

theorem euclidean_iff (s : X → SchwingerRange r) :
    @Measurable X _ _ (schwinger r) s ↔ SchwingerMeasurable (fun x => (s x).val) := by
  rw [schwinger,measurable_comap_iff,measurable_pi_iff]
  exact ⟨fun h => ⟨fun i f => h ⟨_,i,f⟩⟩,fun h a => h.eval a.2.1 a.2.2⟩

theorem minkowski_iff (w : X → WightmanRange r) :
    @Measurable X _ _ (wightman r) w ↔ WightmanMeasurable (fun x => (w x).val) := by
  rw [wightman,measurable_comap_iff,measurable_pi_iff]
  exact ⟨fun h => ⟨fun i f => h ⟨_,i,f⟩⟩,fun h a => h.eval a.2.1 a.2.2⟩

theorem measurable_to (r : Tag → ℕ) :
    @Measurable _ _ (wightman r) (schwinger r) (tensorEquiv r) := by
  let := wightman r
  apply (euclidean_iff (tensorEquiv r)).mpr
  have h := (minkowski_iff (id : WightmanRange r → WightmanRange r)).mp measurable_id
  exact h.inversion (fun w => (tensorEquiv_iff w _).mp rfl) (fun w => w.property)

theorem measurable_from (r : Tag → ℕ) :
    @Measurable _ _ (schwinger r) (wightman r) (tensorEquiv r).symm := by
  let := schwinger r
  apply (minkowski_iff (tensorEquiv r).symm).mpr
  have h := (euclidean_iff (id : SchwingerRange r → SchwingerRange r)).mp measurable_id
  exact h.inversion (fun s => (tensorEquiv_iff _ s).mp ((tensorEquiv r).apply_symm_apply s))
    (fun s => ((tensorEquiv r).symm s).property)

end Evaluation

def measurableTensorEquiv (r : Tag → ℕ) :
    @MeasurableEquiv (WightmanRange r) (SchwingerRange r)
      (Evaluation.wightman r) (Evaluation.schwinger r) :=
  @MeasurableEquiv.mk _ _ (Evaluation.wightman r) (Evaluation.schwinger r)
    (tensorEquiv r) (Evaluation.measurable_to r) (Evaluation.measurable_from r)

end TensorOS
