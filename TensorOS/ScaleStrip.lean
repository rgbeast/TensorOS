module

public import TensorOS.ClockScale

@[expose] public section

/-!
# A holomorphic scale parameter on compact tests

The allowed open neighborhood of the real parameter axis depends on
the support of the test and on the ordered heights. The values of G
outside the time tube never enter the integral.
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
open MeasureTheory Boost
open Complex (I)
namespace Ward
variable {n : ℕ} {G : Chronos.FunctionAt n} {a : Events n → ℂ}
  {f g : Test n} {u : Times n} {z : ℂ} {K : Set (Events n)} {q : ℝ}

def stamp (u : Times n) (z : ℂ) (x : Events n) (j : Fin n) :=
  (u j : ℂ) - z * I * (x j 0 : ℂ)

lemma stamp_cont (u : Times n) : Continuous (Function.uncurry (stamp u)) := by
  unfold Function.uncurry stamp; fun_prop

lemma stamp_diff (u : Times n) (x : Events n) :
    Differentiable ℂ (fun z => stamp u z x) := by unfold stamp; fun_prop

def safe (u : Times n) (K : Set (Events n)) :=
  {z | ∀ x ∈ K, stamp u z x ∈ Chronos.tube n}

lemma safe_open (u : Times n) (hk : IsCompact K) : IsOpen (safe u K) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let V := Function.uncurry (stamp u) ⁻¹' Chronos.tube n
  have ho : IsOpen V := (Chronos.tube_open _).preimage (stamp_cont u)
  have he : {z} ×ˢ K ⊆ V := by
    rintro ⟨w,x⟩ ⟨hw,hx⟩
    rw [show w = z from hw]
    exact hz x hx
  obtain ⟨U,W,hU,_,ha,hW,ht⟩ := generalized_tube_lemma isCompact_singleton hk ho he
  exact mem_of_superset (hU.mem_nhds (ha (mem_singleton _)))
    (fun _ hw x hx => ht (show (_,x) ∈ U ×ˢ W from ⟨hw,hW hx⟩))

lemma real_safe (hu : StrictMono u) (K : Set (Events n)) (t : ℝ) :
    (t : ℂ) ∈ safe u K := by
  intro x _ j k hjk
  simpa [stamp] using! hu hjk

lemma imag_stamp (u : Times n) (q : ℝ) (x : Events n) :
    stamp u (q*I) x = Newton.asComplex (u + q • times n x) := by
  funext j
  simp [stamp,mul_assoc,Newton.asComplex,times_apply]

def probe (G : Chronos.FunctionAt n) (u : Times n) (f : Test n) (z : ℂ) :=
  ∫ x, G x (stamp u z x) * f x

lemma integrand (h : Chronos.Continues a G) (hs : tsupport ⇑f ⊆ K)
    (hz : z ∈ safe u K) : Continuous (fun x => G x (stamp u z x) * f x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport ⇑f
  · have hc : Continuous (fun x => (x,stamp u z x)) :=
      continuous_id.prodMk ((stamp_cont u).comp (continuous_const.prodMk continuous_id))
    exact ((h.continuous x _ (hz x (hs hx))).comp (f := fun y => (y,stamp u z y))
      hc.continuousAt).mul f.continuous.continuousAt
  apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  change f y = 0 at hy
  simp [hy]

lemma integrable (h : Chronos.Continues a G) (hc : HasCompactSupport ⇑f)
    (hs : tsupport ⇑f ⊆ K) (hz : z ∈ safe u K) :
    Integrable (fun x => G x (stamp u z x) * f x) :=
  (integrand h hs hz).integrable_of_hasCompactSupport hc.mul_left

theorem probe_diff (h : Chronos.Continues a G) (hk : IsCompact K)
    (hs : tsupport ⇑f ⊆ K) (u : Times n) :
    DifferentiableOn ℂ (probe G u f) (safe u K) := by
  refine Forward.holomorphic_integral volume
    (F := fun z x => G x (stamp u z x) * f x) (safe_open u hk)
    (fun _ hz => integrand h hs hz) ?_ ?_
  · intro x
    by_cases hx : x ∈ K
    · have hm : MapsTo (fun z => stamp u z x) (safe u K) (Chronos.tube n) :=
        fun _ hz => hz x hx
      exact ((h.holomorphic x).comp (stamp_diff u x).differentiableOn hm).mul_const _
    simp only [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),mul_zero]
    exact differentiableOn_const _
  intro L hl hh
  have hc : ContinuousOn (fun p : ℂ × Events n => G p.2 (stamp u p.1 p.2)) (L ×ˢ K) := by
    intro p hp
    have he := continuous_snd.prodMk (stamp_cont u)
    exact ((h.continuous _ _ (hh hp.1 _ hp.2)).comp
      (f := fun p : ℂ × Events n => (p.2,stamp u p.1 p.2)) (x := p) he.continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := (hl.prod hk).exists_bound_of_continuousOn hc
  have hi : Integrable (⇑f) (volume : Measure (Events n)) :=
    f.continuous.integrable_of_hasCompactSupport (hk.of_isClosed_subset (isClosed_tsupport _) hs)
  refine ⟨_,hi.norm.const_mul C,fun w hw x => ?_⟩
  rw [norm_mul]
  by_cases hx : f x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right (hC (w,x) ⟨hw,hs (subset_tsupport _ hx)⟩) (norm_nonneg _)

end Ward

end TensorOS
