module

public import TensorOS.WickCharts

@[expose] public section

/-!
# Common holomorphic continuation for any two orderings

In a rotated tube the tensor on the original polarizations is obtained
by a finite sum with Wick factors. On the overlap with a permuted tube
the sum is exactly the permuted component function.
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
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F : AnalyticData.Family r}

lemma factors_perm (i : Fin n → Index r) (σ : Equiv.Perm (Fin n)) :
    factors (i ∘ σ) = factors i :=
  Equiv.prod_comp σ (fun k => Wightman.Multiplet.phase (i k))

def chartValue (F : AnalyticData.Family r) (U : Mat) (i : Fin n → Index r)
    (z : ComplexPoints n) :=
  (factors i)⁻¹ * ∑ b : Indices i, tensorEntry (liftMat U) i b *
    (factors (reindex i b) * F (reindex i b) (rotateC U n z))

theorem Holomorphic.chart (hf : Holomorphic F) (U : Mat) (i : Fin n → Index r) :
    DifferentiableOn ℂ (chartValue F U i) (rotateC U n ⁻¹' tube n) := by
  unfold chartValue
  apply DifferentiableOn.const_mul
  exact DifferentiableOn.fun_sum fun b _ =>
    (((hf (reindex i b)).comp (rotateC U n).differentiable.differentiableOn
      (mapsTo_preimage _ _)).const_mul _).const_mul _

lemma chart_wick (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    {U : Mat} (hu : Rotation U) (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r)
    {x : Events n} (hx : x ∈ common U σ) :
    chartValue F U i (wick x) = F (i ∘ σ) (rearrangeC σ (wick x)) := by
  rw [chartValue,rotateC_wick,rearrangeC_wick]
  have he := common_trace h hf e e₃ hu σ i hx
  simp only [euclideanTrace,factors_perm] at he
  rw [he,inv_mul_cancel_left₀ (factors_ne _)]

theorem exchange (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    {U : Mat} (hu : Rotation U) (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r)
    {z : ComplexPoints n} (hz : rotateC U n z ∈ tube n) (hs : rearrangeC σ z ∈ tube n) :
    chartValue F U i z = F (i ∘ σ) (rearrangeC σ z) := by
  have hg := (hf.chart U i).mono (show overlap U σ ⊆ _ from inter_subset_left)
  have hk := ((hf (i ∘ σ)).comp (rearrangeC σ).differentiable.differentiableOn
    (mapsTo_preimage _ _)).mono (show overlap U σ ⊆ _ from inter_subset_right)
  exact overlap_unique hg hk (fun x hx => chart_wick h hf e e₃ hu σ i hx)
    (show z ∈ overlap U σ from ⟨hz,hs⟩)

lemma exchange_id (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    {U : Mat} (hu : Rotation U) (i : Fin n → Index r)
    {z : ComplexPoints n} (hz : rotateC U n z ∈ tube n) (hs : z ∈ tube n) :
    chartValue F U i z = F i z :=
  exchange h hf e e₃ hu (Equiv.refl _) i hz hs

/-- A local holomorphic extension common to the two orderings. -/
def CommonExtension (F : AnalyticData.Family r) (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r)
    (z : ComplexPoints n) :=
  ∃ (V : Set (ComplexPoints n)) (G : ComplexPoints n → ℂ),
    IsOpen V ∧ z ∈ V ∧ DifferentiableOn ℂ G V ∧
      EqOn G (F i) (V ∩ tube n) ∧
      EqOn G (F (i ∘ σ) ∘ rearrangeC σ) (V ∩ (rearrangeC σ ⁻¹' tube n))

theorem common_extension (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r) {z : ComplexPoints n}
    (hz : ∃ U : Mat, Rotation U ∧ rotateC U n z ∈ tube n) : CommonExtension F σ i z := by
  obtain ⟨U,hu,hr⟩ := hz
  exact ⟨_,_,(Forward.domain_open _).preimage (rotateC U n).continuous,hr,hf.chart U i,
    fun _ hw => exchange_id h hf e e₃ hu i hw.1 hw.2,
    fun _ hw => exchange h hf e e₃ hu σ i hw.1 hw.2⟩

end TensorOS
