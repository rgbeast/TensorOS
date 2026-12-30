module

public import TensorOS.SlabSpan

@[expose] public section

/-!
# Slab cutoffs on the chronological chamber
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

variable {x : Events n}

lemma window_width (hx : x ∈ positiveTimes n) :
    ∃ d : ℝ, 0 < d ∧ (∀ j, d < x j 0) ∧
      ∀ i j, i < j → x i 0 + d < x j 0 - d := by
  have ht : ∀ᶠ d in 𝓝 (0:ℝ), ∀ j, d < x j 0 :=
    eventually_all.mpr (fun j => gt_mem_nhds (hx.2 j))
  have hu : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i j, i < j → x i 0 + d < x j 0 - d := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i < j
    · have hp : 0 < (x j 0 - x i 0)/2 := half_pos (sub_pos.mpr (hx.1 he))
      filter_upwards [gt_mem_nhds hp] with d hd
      intro _
      change d < (x j 0 - x i 0)/2 at hd
      linarith
    exact Eventually.of_forall fun _ h => (he h).elim
  have ha : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  exact (ha.and
    (eventually_nhdsWithin_of_eventually_nhds (ht.and hu))).exists

lemma local_slab (hx : x ∈ positiveTimes n) :
    ∃ p : Slab n, ∃ V : Set (Events n), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, p.test y = 1 := by
  obtain ⟨d,hd,hb,hs⟩ := window_width hx
  let s : Window n :=
    ⟨fun j => x j 0 - d,fun j => x j 0 + d,fun j => sub_pos.mpr (hb j),
      fun j => by linarith,hs⟩
  let p (i : Fin n) : ContDiffBump (x i) := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  let f (i : Fin n) : Site :=
    ((p i).hasCompactSupport.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (p i).contDiff)
  have hc (i) : HasCompactSupport ⇑(f i) :=
    (p i).hasCompactSupport.comp_left (g := Complex.ofRealCLM) (map_zero _)
  have h : s.contains f := by
    intro i v hv
    have hp : p i v ≠ 0 := fun he => hv (by
      change (p i v : ℂ) = 0
      rw [he,Complex.ofReal_zero])
    have hm := subset_tsupport ⇑(p i) hp
    rw [(p i).tsupport_eq,mem_closedBall,dist_eq_norm] at hm
    have ha : |v 0 - x i 0| ≤ d := (norm_le_pi_norm (v - x i) 0).trans hm
    rcases abs_le.mp ha with ⟨hu,hw⟩
    change x i 0 - d ≤ v 0 ∧ v 0 ≤ x i 0 + d
    constructor <;> linarith
  let a : Slab n := ⟨s,f,hc,fun _ _ => rfl,h⟩
  refine ⟨a,ball x (d/2),isOpen_ball,mem_ball_self (half_pos hd),?_⟩
  intro y hy
  rw [Slab.test,product_apply]
  apply Finset.prod_eq_one
  intro i _
  rw [mem_ball,dist_eq_norm] at hy
  have hv : y i ∈ closedBall (x i) (p i).rIn := by
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_le_pi_norm (y-x) i).trans hy.le
  change (p i (y i) : ℂ) = 1
  rw [(p i).one_of_mem_closedBall hv,Complex.ofReal_one]

lemma mask_zero {W : Form n} (h : ∀ f ∈ span n, W f = 0) (p : Slab n) :
    W.comp (mask p) = 0 := product_ext fun f => h _ (mask_product p f)

theorem compact_zero {W : Form n} (h : ∀ f ∈ span n, W f = 0)
    (f : Test n) (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ positiveTimes n) :
    W f = 0 := by
  have hu (x : positiveTimes n) := local_slab x.property
  choose p V ho hv hp using hu
  have hh (i : positiveTimes n) : Carriers.OnCompact (V i)ᶜ W := by
    intro g _ hg
    have he : g = mask (p i) g := by
      apply SchwartzMap.ext
      intro y
      rw [mask_apply]
      by_cases hy : y ∈ V i
      · rw [hp i y hy,one_mul]
      have hz : g y = 0 := (hg y hy).eq_of_nhds
      rw [hz,mul_zero]
    calc
      W g = W (mask (p i) g) := congrArg W he
      _ = 0 := DFunLike.congr_fun (mask_zero h (p i)) g
  have hs' : tsupport ⇑f ⊆ ⋃ i, V i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hs hx⟩,hv ⟨x,hs hx⟩⟩
  obtain ⟨s,he⟩ := (show IsCompact (tsupport ⇑f) from hf).elim_finite_subcover V ho hs'
  apply Insertion.all_inter s (fun i => (ho i).isClosed_compl) hh f hf
  intro z hz
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro hn
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (he hn)
  exact hz i hi hz'

end TensorOS.CompactOS
