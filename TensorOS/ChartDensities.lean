module

public import TensorOS.OrderingCharts
public import TensorOS.Permutations
public import TensorOS.FlatDetermination

@[expose] public section

/-!
# Reconstruction on every rotated ordering chart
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
namespace Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
variable {B : ComponentData.Kernels r} {x : Events n}

namespace Chart
variable (p : Chart n)

def value (A : Schwinger r) (i : Fin n → Index r) (x : Events n) : ℂ :=
  ∑ b : Indices i, tensorEntry (liftMat p.matrix) i b *
    A (reindex i b ∘ p.perm) (p.place x)

lemma continuous (h : OrderedDensity S A) (i : Fin n → Index r) :
    ContinuousOn (p.value A i) p.patch :=
  continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul
    ((h.continuous _).comp p.place_cont.continuousOn fun _ hx => hx)

theorem pair (h : OrderedDensity S A) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) (f : ZeroTest n) (hc : HasCompactSupport ⇑f.val)
    (hs : tsupport ⇑f.val ⊆ p.patch) :
    S i f = ∫ x, p.value A i x * f.val x := by
  have hs' : ∀ y ∈ tsupport ⇑f.val, Injective y := fun _ hy => p.clear (hs hy)
  let g := push p.proper 0 f hc hs'
  have hg : tsupport ⇑g.val ⊆ rearrange p.perm ⁻¹' chronological n :=
    push_support _ _ _ _ _ (fun _ hy => hs hy)
  let j := fun b : Indices i => reindex i b ∘ p.perm
  let c := fun b : Indices i => tensorEntry (liftMat p.matrix) i b
  have hd (b : Indices i) :
      ContinuousOn (A (j b) ∘ p.place) p.patch :=
    (h.continuous _).comp p.place_cont.continuousOn fun _ hy => hy
  have hi (b : Indices i) (_ : b ∈ Finset.univ) :=
    (pairing_integrable p.patch_open (hd b) hc hs).const_mul (c b)
  rw [← e.affine i p.proper 0 f hc hs']
  simp only [value, Finset.sum_mul, mul_assoc]
  erw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun b _ => ?_
  erw [integral_const_mul, h.permuted e₃ _ p.perm g (push_compact _ _ _ _ _) (fun _ hy => hg hy),
    push_pair p.proper 0 f hc hs' (A (j b) ∘ rearrange p.perm)]
  rfl

theorem agrees (q : Chart n) (h : OrderedDensity S A) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) :
    EqOn (p.value A i) (q.value A i) (p.patch ∩ q.patch) :=
  TensorOS.recover (p.patch_open.inter q.patch_open) (fun _ hx => p.clear hx.1)
    ((p.continuous h i).mono inter_subset_left) ((q.continuous h i).mono inter_subset_right)
    fun f hc hs => (p.pair h e e₃ i f hc (hs.trans inter_subset_left)).symm.trans
      (q.pair h e e₃ i f hc (hs.trans inter_subset_right))

end Chart

def fromOrdered (A : Schwinger r) : Schwinger r := by
  classical
  exact fun i x =>
    if hx : Injective x then (Chart.cover x hx).choose.value A i x else 0

theorem fromOrdered_chart (h : OrderedDensity S A) (e : E1 S) (e₃ : E3 S)
    (p : Chart n) (i : Fin n → Index r) :
    EqOn (fromOrdered A i) (p.value A i) p.patch := by
  intro x hx
  have hh : Injective x := p.clear hx
  rw [fromOrdered,dite_eq_left hh]
  exact (Chart.cover x hh).choose.agrees p h e e₃ i ⟨(Chart.cover x hh).choose_spec,hx⟩

theorem fromOrdered_cont (h : OrderedDensity S A) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) : ContinuousOn (fromOrdered A i) (clear n) := by
  intro x hx
  obtain ⟨p,hp⟩ := Chart.cover x hx
  have hm := p.patch_open.mem_nhds hp
  exact (((p.continuous h i).continuousAt hm).congr_of_eventuallyEq
    (eventuallyEq_of_mem hm (fromOrdered_chart h e e₃ p i))).continuousWithinAt

theorem fromOrdered_ordered (h : OrderedDensity S A) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) : EqOn (fromOrdered A i) (A i) (chronological n) := by
  intro x hx
  obtain ⟨p,hp⟩ := Chart.cover x (chronological_injective hx)
  refine (fromOrdered_chart h e e₃ p i hp).trans ?_
  refine TensorOS.recover (p.patch_open.inter (chronological_open n)) (fun _ hy => p.clear hy.1)
    ((p.continuous h i).mono inter_subset_left) ((h.continuous i).mono inter_subset_right) ?_ ⟨hp,hx⟩
  exact fun f hc hs => (p.pair h e e₃ i f hc (hs.trans inter_subset_left)).symm.trans
    (h.pairing i f hc (hs.trans inter_subset_right))

theorem fromOrdered_pair (h : OrderedDensity S A) (e : E1 S) (s : E3 S)
    (i : Fin n → Index r) (hd : Moderate (fromOrdered A i)) (f : ZeroTest n) :
    S i f = ∫ x, fromOrdered A i x * f.val x := by
  suffices S i = hd.pair from DFunLike.congr_fun this f
  apply hd.recover (U := Chart.patch) Chart.patch_open Chart.clear Chart.cover
  intro p g hc hs
  rw [p.pair h e s i g hc hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : g.val x = 0
  · rw [hx,mul_zero,mul_zero]
  rw [fromOrdered_chart h e s p i (hs (subset_tsupport _ hx))]

def gather (F : AnalyticData.Family r) : Schwinger r := fromOrdered (euclideanTrace F)

variable {F : AnalyticData.Family r}

theorem gather_chart (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (p : Chart n) (i : Fin n → Index r) :
    EqOn (gather F i) (p.value (euclideanTrace F) i) p.patch :=
  fromOrdered_chart (h.density hf) e e₃ p i

theorem gather_cont (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) : ContinuousOn (gather F i) (clear n) :=
  fromOrdered_cont (h.density hf) e e₃ i

theorem gather_ordered (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) : EqOn (gather F i) (euclideanTrace F i) (chronological n) :=
  fromOrdered_ordered (h.density hf) e e₃ i

end Separated

end TensorOS
