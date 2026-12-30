module

public import TensorOS.SlabPositivity
public import TensorWightman.Bochner

@[expose] public section

/-!
# Generation of the full reflection space by real slab products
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

open scoped InnerProductSpace
variable {X : Distributions r} (e : E2 X)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The inherited Schwartz topology on the positive chamber. -/
def chamber (n : ℕ) : Submodule ℂ (Test n) where
  carrier := {f | tsupport ⇑f ⊆ positiveTimes n}
  zero_mem' := by simp
  add_mem' := fun hf hg => (tsupport_add _ _).trans (union_subset hf hg)
  smul_mem' := fun c _ h => (tsupport_smul_subset_right (fun _ => c) _).trans h

def Slab.positiveTest (p : Slab n) : chamber n := ⟨p.test,p.support⟩

/-- Compare continuous linear maps with values in any complex normed
space by comparing on the restricted products. -/
theorem slab_ext {L N : chamber n →L[ℂ] E} (h : ∀ p : Slab n,
    L p.positiveTest = N p.positiveTest) : L = N := by
  have hu (f : Test n) (hf : f ∈ span n) : ∃ hs : f ∈ chamber n, L ⟨f,hs⟩ = N ⟨f,hs⟩ := by
    unfold span at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨p,rfl⟩ := hf
      exact ⟨p.support,h p⟩
    | zero => exact ⟨(chamber n).zero_mem,(map_zero L).trans (map_zero N).symm⟩
    | add f g _ _ hf hg =>
      obtain ⟨sf,hf⟩ := hf
      obtain ⟨sg,hg⟩ := hg
      refine ⟨(chamber n).add_mem sf sg,?_⟩
      change L (⟨f,sf⟩ + ⟨g,sg⟩) = N (⟨f,sf⟩ + ⟨g,sg⟩)
      rw [map_add,map_add,hf,hg]
    | smul c f _ hf =>
      obtain ⟨sf,hf⟩ := hf
      refine ⟨(chamber n).smul_mem c sf,?_⟩
      change L (c • (⟨f,sf⟩ : chamber n)) = N (c • (⟨f,sf⟩ : chamber n))
      rw [map_smul,map_smul,hf]
  apply ContinuousLinearMap.ext
  intro f
  let a : Packet (fun _ : Unit => 0) := ⟨n,fun _ => ⟨(),Fin.elim0⟩,f.val,f.property⟩
  obtain ⟨v,hv,ht⟩ := approximate a
  choose hs he using (fun k => hu (v k) (hv k))
  let g := fun k => (⟨v k,hs k⟩ : chamber n)
  have hg : Tendsto g atTop (𝓝 f) := tendsto_subtype_rng.mpr ht
  exact tendsto_nhds_unique ((L.continuous.tendsto _).comp hg)
    (((N.continuous.tendsto _).comp hg).congr (fun k => (he k).symm))

lemma vector_eq {u v : e.Space} (h : ∀ a : Packet r, ⟪e.vector a,u⟫_ℂ = ⟪e.vector a,v⟫_ℂ) :
    u = v := by
  apply sub_eq_zero.mp
  apply e.reflectionSpace.total.test
  intro a
  change ⟪e.vector a,u-v⟫_ℂ = 0
  rw [inner_sub_right,h,sub_self]

def vectorMap (i : Fin n → Index r) : chamber n →L[ℂ] e.Space where
  toFun f := e.vector (packetOf i f)
  map_add' f g := by
    apply vector_eq e
    intro a
    simp only [inner_add_right,e.gram,← ambient_packet]
    exact ambient_add_right X a.labels i a.test f.val g.val
  map_smul' c f := by
    apply vector_eq e
    intro a
    simp only [RingHom.id_apply,inner_smul_right,e.gram,← ambient_packet]
    exact ambient_smul_right X a.labels i c a.test f.val
  cont := e.vector_cont i

theorem total : Last.Total (fun a : Chain r => e.vector a.packet) := by
  apply Reeh.total_of_inner
  intro u hu
  apply e.reflectionSpace.total.test
  intro a
  have hz : (innerSL ℂ u).comp (vectorMap e a.labels) = 0 := by
    apply slab_ext
    intro p
    rw [_root_.zero_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
    exact hu ⟨a.size,a.labels,p⟩
  have he : ⟪u,e.vector a⟫_ℂ = 0 := by
    have hh := DFunLike.congr_fun hz ⟨a.test,a.support⟩
    rw [_root_.zero_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply] at hh
    exact hh
  change ⟪e.vector a,u⟫_ℂ = 0
  rw [← inner_conj_symm,he,map_zero]

/-- No growth, symmetry or clustering assumption enters the Hilbert space comparison. -/
theorem unitary :
    ∃! U : Positive.Hilbert (positive_of_joint e) ≃ₗᵢ[ℂ] e.Space,
      ∀ a : Chain r, U ((Positive.reflection (positive_of_joint e)).vector a) = e.vector a.packet :=
  (Positive.reflection (positive_of_joint e)).comparison _ (total e) fun a b => e.gram a.packet b.packet

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem embedding (w : Chain r → H) (h : ∀ a b, ⟪w a,w b⟫_ℂ = gram (restrict X) a b) :
    ∃! U : e.Space →ₗᵢ[ℂ] H, ∀ a : Chain r, U (e.vector a.packet) = w a := by
  obtain ⟨U,hU⟩ := Last.gram_embed (b := w)
    (fun a b => (e.gram a.packet b.packet).trans (h a b).symm) (total e).test
  refine ⟨U,hU,fun V hV => ?_⟩
  have he : V.toContinuousLinearMap = U.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (total e)
    rintro _ ⟨i,rfl⟩
    exact (hV i).trans (hU i).symm
  exact LinearIsometry.ext fun x => DFunLike.congr_fun he x

end TensorOS.CompactOS
